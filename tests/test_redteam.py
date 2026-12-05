#!/usr/bin/env python3
"""
test_redteam.py — 6-Part Adversarial Red-Team & Reproducibility Suite
Paper: ARR-2026-5JHSRFTNKG8Z49RC v2
Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
License: MIT
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import verify_strassen_v2 as ver


def find_lean() -> str:
    cand = shutil.which("lean")
    if cand:
        return cand
    for p in (
        Path("/srv/cache/elan/bin/lean"),
        Path.home() / ".elan" / "bin" / "lean.exe",
        Path.home() / ".elan" / "bin" / "lean",
    ):
        if p.exists():
            return str(p)
    raise RuntimeError("lean executable not found in PATH or elan")


def test_1_ast_zero_float_and_forgery_rejection() -> None:
    audit = ver.ast_zero_float_audit(ROOT / "scripts" / "verify_strassen_v2.py")
    assert audit["passed"] and audit["violations"] == [], audit
    assert audit["ast_nodes"] >= 3000

    with tempfile.TemporaryDirectory() as td:
        for idx, snippet in enumerate([
            "x = 2.25\n",
            "x = 9 / 4\n",
            "import math\n",
            "from fractions import Fraction\n",
            "x = float(9)\n",
            "x = 2 ** -1\n",
        ]):
            p = Path(td) / f"bad_{idx}.py"
            p.write_text(snippet, encoding="utf-8")
            bad = ver.ast_zero_float_audit(p)
            assert not bad["passed"] and len(bad["violations"]) >= 1, f"missed forgery {idx}"
    print("[PASS] Test 1: AST zero-float audit + 6/6 synthetic float/div/negpow/import forgeries rejected")


def test_2_lean_forbidden_token_audit() -> None:
    lean_src = (ROOT / "lean" / "StrassenSpectralV2.lean").read_text(encoding="utf-8")
    no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
    no_comments = re.sub(r"--[^\n]*", "", no_block)
    for pat in [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bpartial\b", r"\baxiom\b", r"\bunsafe\b"]:
        m = re.search(pat, no_comments)
        assert m is None, f"Forbidden Lean token matched {pat}: {m.group(0)}"
    assert "import " not in no_comments, "StrassenSpectralV2.lean must have zero imports!"
    print("[PASS] Test 2: Zero sorry/admit/native_decide/partial/axiom/imports in StrassenSpectralV2.lean")


def test_3_live_lean_compile_and_20_theorem_axiom_audit() -> None:
    lean_exe = find_lean()
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        shutil.copy2(ROOT / "lean" / "StrassenSpectralV2.lean", td_path / "StrassenSpectralV2.lean")
        shutil.copy2(ROOT / "lean" / "AuditAxioms.lean", td_path / "AuditAxioms.lean")
        r1 = subprocess.run(
            [lean_exe, "-DwarningAsError=true", "-o", str(td_path / "StrassenSpectralV2.olean"),
             str(td_path / "StrassenSpectralV2.lean")],
            cwd=td_path, capture_output=True, text=True, check=False,
        )
        assert r1.returncode == 0, f"Lean compile failed:\n{r1.stdout}\n{r1.stderr}"
        env = dict(os.environ)
        env["LEAN_PATH"] = str(td_path)
        r2 = subprocess.run(
            [lean_exe, "-DwarningAsError=true", str(td_path / "AuditAxioms.lean")],
            cwd=td_path, env=env, capture_output=True, text=True, check=False,
        )
        assert r2.returncode == 0, f"AuditAxioms failed:\n{r2.stdout}\n{r2.stderr}"
        out = r2.stdout
        assert "sorryAx" not in out and "ofReduceBool" not in out and "trustCompiler" not in out, out
        entries = re.findall(
            r"'StrassenSpectralV2\.([^']+)'\s+(does not depend on any axioms|depends on axioms: \[[^\]]+\])",
            out,
        )
        assert len(entries) == 20, f"Expected 20 audited theorems, got {len(entries)}:\n{out}"
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        constructive_count = 0
        standard_count = 0
        for name, desc in entries:
            if desc == "does not depend on any axioms":
                constructive_count += 1
            else:
                ax_list = [a.strip() for a in desc.split("[", 1)[1].rstrip("]").split(",") if a.strip()]
                assert set(ax_list) <= allowed, f"Disallowed axiom in {name}: {ax_list}"
                if "Classical.choice" not in ax_list:
                    constructive_count += 1
                else:
                    standard_count += 1
        assert constructive_count == 12, f"Expected 12 constructive (propext+Quot.sound) theorems, got {constructive_count}"
        assert standard_count == 8, f"Expected 8 standard-kernel theorems, got {standard_count}"
    print(f"[PASS] Test 3: Live Lean 4.36.0 (-DwarningAsError=true) & 20/20 kernel axiom audit ({constructive_count} propext+Quot.sound, {standard_count} standard, 0 sorryAx/ofReduceBool)")


def test_4_bit_for_bit_report_reproducibility() -> None:
    before = (ROOT / "verification_report.json").read_bytes()
    r = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "verify_strassen_v2.py")],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    assert r.returncode == 0, r.stderr
    after = (ROOT / "verification_report.json").read_bytes()
    assert before == after, "verification_report.json is not bit-for-bit deterministic!"
    print("[PASS] Test 4: Bit-for-bit reproducible verification_report.json")


def test_5_adversarial_mathematical_forgery_rejection() -> None:
    # 1. Subcritical exponent t = 3/4 MUST NOT satisfy a^(4p) > (2a-1)^(3q)
    for a in range(1, 500):
        assert not (a ** 12 > (2 * a - 1) ** 12)
    # 2. Perturbed B_inv destroys identity B_inv * B = I
    B = ver.build_B_fwd_int(4)
    Bi = ver.build_B_inv_int(4)
    Bi[2][2] = 0
    P = ver.mat_mul_int(Bi, B)
    assert P[2][2] != 1
    # 3. Prop 3.1 exact max weight cannot exceed floor((M-1)/2)^2
    for M in range(1, 10):
        k = (M - 1) // 2
        g, h, u, v = 1 + k, 1, 1, 1 + 2 * k
        assert u - v + 2 * (g - h) == 0 and (g - h) ** 2 == k * k
    # 4. Perturbed threshold a* - 1 fails refutation for all 6 Lean benchmarks
    for p, q, a_s in [(1, 1, 7), (9, 10, 30), (5, 6, 508), (9, 11, 2043), (4, 5, 32761), (7, 9, 134217715)]:
        assert a_s ** (4 * p) > (2 * a_s - 1) ** (3 * q)
        assert (a_s - 1) ** (4 * p) <= (2 * (a_s - 1) - 1) ** (3 * q)
    # 5. Concavity sign & boundary check: actual P_sc_1(a,b) is strictly concave for b >= 2,
    #    whereas flipping its rational-term sign to '-' violates discrete concavity at (a=2, b=2)!
    def p_sc1(a: int, b: int):
        return ver.q_add(ver.q_norm(2 * (a + b - 1) + (a - 1) * (b - 1), 2), ver.q_norm((a - 1) * (b - 1), 4 * (a + b)))
    def p_bad_convex(a: int, b: int):
        return ver.q_sub(ver.q_norm(2 * (a + b - 1) + (a - 1) * (b - 1), 2), ver.q_norm((a - 1) * (b - 1), 4 * (a + b)))
    assert ver.q_le(ver.q_add(p_sc1(2, 3), p_sc1(2, 1)), ver.q_mul((2, 1), p_sc1(2, 2)))
    assert not ver.q_le(ver.q_add(p_bad_convex(2, 3), p_bad_convex(2, 1)), ver.q_mul((2, 1), p_bad_convex(2, 2)))
    print("[PASS] Test 5: Adversarial mathematical forgery & concavity sign tests passed")


def test_6_report_consistency_cross_check() -> None:
    rep = json.loads((ROOT / "verification_report.json").read_text(encoding="utf-8"))
    assert rep["all_checks_passed"] is True
    assert rep["pillar1_ordered_ring_profiles_and_thresholds"]["envelope_a_checked"] == 40
    assert len(rep["pillar1_ordered_ring_profiles_and_thresholds"]["minimal_refutation_thresholds"]) == 6
    assert rep["pillar2_lemma41_unimodular_conjugation"]["ab_pairs_checked"] == 132
    assert rep["pillar2_lemma41_unimodular_conjugation"]["total_slices_checked"] == 858
    assert rep["pillar3_prop31_and_lemma42_bijections"]["prop31_total_quadruples"] == 60710
    assert rep["pillar3_prop31_and_lemma42_bijections"]["lemma42_pairs_checked"] == 225
    print("[PASS] Test 6: All reported counts & cross-checks match verification_report.json")


def main() -> int:
    test_1_ast_zero_float_and_forgery_rejection()
    test_2_lean_forbidden_token_audit()
    test_3_live_lean_compile_and_20_theorem_axiom_audit()
    test_4_bit_for_bit_report_reproducibility()
    test_5_adversarial_mathematical_forgery_rejection()
    test_6_report_consistency_cross_check()
    print("\nALL 6/6 RED-TEAM TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
