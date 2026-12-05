#!/usr/bin/env python3
"""
verify_strassen_v2.py — Pure-Integer, AST-Audited Zero-Float Verifier
Paper: ARR-2026-5JHSRFTNKG8Z49RC v2
Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
License: MIT

Zero floating-point arithmetic, zero true-division (`/`), zero external math libraries:
uses Python `int` exclusively and self-audits its own AST before executing verification.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent

FORBIDDEN_NAMES = frozenset({
    "float", "complex", "round", "math", "cmath", "numpy", "np",
    "scipy", "cvxpy", "decimal", "Decimal", "fractions", "Fraction",
})


def ast_zero_float_audit(source_path: Path) -> Dict[str, object]:
    """Audit a Python file AST for zero floats, zero true-division, and zero forbidden names."""
    src = source_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(source_path))
    violations: List[str] = []
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            violations.append(f"line {getattr(node, 'lineno', '?')}: float/complex literal")
        elif isinstance(node, ast.Div):
            violations.append(f"line {getattr(node, 'lineno', '?')}: true-division operator '/'")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                violations.append(f"line {getattr(node, 'lineno', '?')}: negative exponent in '**'")
            elif isinstance(node.right, ast.Constant) and isinstance(node.right.value, int) and node.right.value < 0:
                violations.append(f"line {getattr(node, 'lineno', '?')}: negative exponent in '**'")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            violations.append(f"line {getattr(node, 'lineno', '?')}: forbidden name '{node.id}'")
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_NAMES:
            violations.append(f"line {getattr(node, 'lineno', '?')}: forbidden attr '{node.attr}'")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_NAMES:
                    violations.append(f"line {getattr(node, 'lineno', '?')}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_NAMES:
                violations.append(f"line {getattr(node, 'lineno', '?')}: forbidden from-import '{node.module}'")
            for alias in node.names:
                if alias.name in FORBIDDEN_NAMES:
                    violations.append(f"line {getattr(node, 'lineno', '?')}: forbidden imported name '{alias.name}'")
    return {
        "file": source_path.name,
        "ast_nodes": node_count,
        "violations": violations,
        "passed": len(violations) == 0,
    }


# --- Pure-Integer Exact Rational Arithmetic (p, q) with q > 0 ---

def int_gcd(a: int, b: int) -> int:
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b != 0:
        a, b = b, a % b
    return a


def q_norm(p: int, q: int) -> Tuple[int, int]:
    if q == 0:
        raise ZeroDivisionError("zero denominator")
    if q < 0:
        p, q = -p, -q
    if p == 0:
        return (0, 1)
    g = int_gcd(p, q)
    return (p // g, q // g)


def q_add(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    return q_norm(x[0] * y[1] + y[0] * x[1], x[1] * y[1])


def q_sub(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    return q_norm(x[0] * y[1] - y[0] * x[1], x[1] * y[1])


def q_mul(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    return q_norm(x[0] * y[0], x[1] * y[1])


def q_le(x: Tuple[int, int], y: Tuple[int, int]) -> bool:
    return x[0] * y[1] <= y[0] * x[1]


def q_lt(x: Tuple[int, int], y: Tuple[int, int]) -> bool:
    return x[0] * y[1] < y[0] * x[1]


def q_pow(x: Tuple[int, int], n: int) -> Tuple[int, int]:
    return q_norm(x[0] ** n, x[1] ** n)


def q_decimal_str(x: Tuple[int, int], digits: int = 8) -> str:
    p, q = q_norm(x[0], x[1])
    neg = p < 0
    if neg:
        p = -p
    scale = 10 ** digits
    scaled = (p * scale) // q
    whole = scaled // scale
    frac = scaled % scale
    s = f"{whole}.{frac:0{digits}d}"
    return ("-" + s) if neg else s


# --- Pillar 1: Exact Lower Envelope, Non-Vacuity Profiles, and Minimal Thresholds a*(t) ---

def pochhammer_envelope(a: int) -> Tuple[int, int]:
    """Return exact rational D_lb(a) = ((3a - 1) / 2) * prod_{m=1}^{a-1} ((3m + 1) / (3m))."""
    num = 3 * a - 1
    den = 2
    for m in range(1, a):
        num *= (3 * m + 1)
        den *= (3 * m)
    return q_norm(num, den)


def verify_pillar1_envelopes_and_profiles() -> Dict[str, object]:
    env_rows = []
    for a in range(1, 41):
        d_lb = pochhammer_envelope(a)
        d_lb_cube = q_pow(d_lb, 3)
        a4 = (a ** 4, 1)
        ceil_t34 = ((2 * a - 1) ** 4, 1)
        assert q_le(a4, d_lb_cube), f"D_lb({a})^3 < a^4"
        if a >= 2:
            assert q_lt(a4, d_lb_cube), f"strict D_lb({a})^3 > a^4 failed"
            assert q_lt(d_lb_cube, ceil_t34), f"strict D_lb({a})^3 < (2a-1)^4 failed"
        if a in (1, 2, 3, 4, 5, 6, 7, 10, 15, 20, 30, 40):
            env_rows.append({
                "a": a,
                "D_lb_dec8": q_decimal_str(d_lb, 8),
                "D_lb_cube_over_a4_dec8": q_decimal_str(q_mul(d_lb_cube, (1, a ** 4)), 8),
            })

    # Finite-grid corroboration of 4 explicit infinite SpectralProfile families
    def p_prod(a: int, b: int) -> Tuple[int, int]:
        return (a * b, 1)

    def p_tight(a: int, b: int) -> Tuple[int, int]:
        return q_norm(3 * (a + b - 1) + (a - 1) * (b - 1), 3)

    def p_strict_concave_half(a: int, b: int) -> Tuple[int, int]:
        # a + b - 1 + (1/2)(a-1)(b-1) + (1/4)(a-1)(b-1)/(a+b)
        base = q_norm(2 * (a + b - 1) + (a - 1) * (b - 1), 2)
        extra = q_norm((a - 1) * (b - 1), 4 * (a + b))
        return q_add(base, extra)

    def p_strict_concave_two_thirds(a: int, b: int) -> Tuple[int, int]:
        # a + b - 1 + (2/3)(a-1)(b-1) + (1/2)(a-1)(b-1)/(a+b+1)
        base = q_norm(3 * (a + b - 1) + 2 * (a - 1) * (b - 1), 3)
        extra = q_norm((a - 1) * (b - 1), 2 * (a + b + 1))
        return q_add(base, extra)

    families = [
        ("P_prod_ab", p_prod),
        ("P_tight_alpha_1_3", p_tight),
        ("P_strict_concave_1_2", p_strict_concave_half),
        ("P_strict_concave_2_3", p_strict_concave_two_thirds),
    ]
    profile_summaries = []
    for name, fn in families:
        a_max = 12
        b_max = 4 * a_max - 1
        strict_concave_cnt = 0
        zero_slack_triple_cnt = 0
        for a in range(1, a_max + 1):
            for b in range(1, b_max + 1):
                val = fn(a, b)
                assert val[0] > 0, f"{name} non-positive at ({a},{b})"
                if b <= a_max:
                    assert fn(a, b) == fn(b, a), f"{name} symmetry failed at ({a},{b})"
            assert fn(1, a) == (a, 1), f"{name} base failed at {a}"
        for a in range(1, a_max + 1):
            for b in range(2, b_max):
                lhs = q_add(fn(a, b + 1), fn(a, b - 1))
                rhs = q_add(fn(a, b), fn(a, b))
                assert q_le(lhs, rhs), f"{name} concavity failed at ({a},{b})"
                if q_lt(lhs, rhs):
                    strict_concave_cnt += 1
        for a in range(1, a_max + 1):
            for h in range(1, a_max + 1):
                b_trip = 3 * h + a - 1
                lhs = q_mul((3, 1), fn(a, h))
                rhs = fn(a, b_trip)
                assert q_le(lhs, rhs), f"{name} tripling failed at ({a},{h})"
                if lhs == rhs:
                    zero_slack_triple_cnt += 1
        for a in range(1, a_max + 1):
            d_a = fn(a, a)
            assert q_le(pochhammer_envelope(a), d_a), f"{name} below D_lb at {a}"
            assert q_le((a ** 4, 1), q_pow(d_a, 3)), f"{name} violated P(a,a)^3 >= a^4 at {a}"
        profile_summaries.append({
            "name": name,
            "grid_a_max": a_max,
            "grid_b_max": b_max,
            "strict_concave_points": strict_concave_cnt,
            "zero_slack_tripling_points": zero_slack_triple_cnt,
            "D_a_max_str": f"{fn(a_max, a_max)[0]}/{fn(a_max, a_max)[1]}" if fn(a_max, a_max)[1] != 1 else str(fn(a_max, a_max)[0]),
        })

    # Exact minimal refutation thresholds a*(t) — universal integer inequality a^(4p) > (2a-1)^(3q)
    # Together with algebraic crossing-monotonicity onset a0 certifying global minimality for ALL k >= 1.
    benchmarks = [
        ("omega=3", 1, 1, 2, 7),
        ("omega=27/10", 9, 10, 6, 30),
        ("omega=5/2", 5, 6, 6, 508),
        ("omega=27/11", 9, 11, 8, 2043),
        ("omega=12/5", 4, 5, 9, 32761),
        ("omega=7/3", 7, 9, 14, 134217715),
    ]
    threshold_rows = []
    for label, p, q, a0, expected_a_star in benchmarks:
        assert 4 * p > 3 * q
        m, d = 3 * q, 4 * p - 3 * q
        # Verify crossing-monotonicity onset conditions at a0 (guaranteeing step monotonicity for all a >= a0)
        N0 = 2 * a0 * a0 + a0 - 1
        assert m < N0 and m * (a0 + d) <= d * N0 and m <= 2 * d * a0
        for k in range(1, a0):
            assert k ** (4 * p) <= (2 * k - 1) ** (3 * q), f"Base range failed at k={k}"
        # Verify exact flip at expected_a_star
        a = expected_a_star
        assert a0 <= a
        assert a ** (4 * p) > (2 * a - 1) ** (3 * q), f"Threshold failed at a={a}"
        assert (a - 1) ** (4 * p) <= (2 * (a - 1) - 1) ** (3 * q), f"Not minimal at a={a}"
        # Also verify universal constructive upper witness a_univ = 2^(3q) satisfies a_univ^(4p) > (2*a_univ-1)^(3q)
        a_univ = 1 << (3 * q)
        assert a_univ ** (4 * p) > (2 * a_univ - 1) ** (3 * q)
        # For small thresholds, also confirm redundantly by exhaustive scan 1..a*-1
        if a <= 40000:
            for k in range(1, a):
                assert k ** (4 * p) <= (2 * k - 1) ** (3 * q)
        threshold_rows.append({
            "label": label,
            "p": p,
            "q": q,
            "monotonicity_onset_a0": a0,
            "a_star": a,
            "univ_witness_2_pow_3q": a_univ,
            "global_minimality_certified": True,
            "exhaustive_minimality_checked": a <= 40000,
        })

    return {
        "envelope_a_checked": 40,
        "envelope_samples": env_rows,
        "nonvacuous_profiles_checked": profile_summaries,
        "minimal_refutation_thresholds": threshold_rows,
    }


# --- Pillar 2: Universal Unimodular Matrix Conjugation (Lemma 4.1) over Z ---

def build_B_fwd_int(e: int) -> List[List[int]]:
    dim = 2 * (e + 1)
    B = [[0 for _ in range(dim)] for _ in range(dim)]
    for i in range(e + 1):
        B[i][i] = 1
    B[2 * e + 1][e + 1] = 1
    for j in range(e):
        col = (e + 2) + j
        B[(e + 1) + j][col] = 1
        B[j + 1][col] = -1
    return B


def build_B_inv_int(e: int) -> List[List[int]]:
    dim = 2 * (e + 1)
    inv = [[0 for _ in range(dim)] for _ in range(dim)]
    # row 0: s_0
    inv[0][0] = 1
    # rows 1..e: s_i + w_{i-1}
    for i in range(1, e + 1):
        inv[i][i] = 1
        inv[i][(e + 1) + (i - 1)] = 1
    # row e+1: w_e
    inv[e + 1][2 * e + 1] = 1
    # kernel rows (e+2)+j: w_j
    for j in range(e):
        inv[(e + 2) + j][(e + 1) + j] = 1
    return inv


def mat_mul_int(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    m, k, n = len(A), len(B), len(B[0])
    out = [[0 for _ in range(n)] for _ in range(m)]
    for i in range(m):
        row_a = A[i]
        row_o = out[i]
        for t in range(k):
            v = row_a[t]
            if v != 0:
                row_b = B[t]
                for j in range(n):
                    if row_b[j] != 0:
                        row_o[j] += v * row_b[j]
    return out


def verify_pillar2_lemma41_conjugation() -> Dict[str, object]:
    inv_checked = 0
    for e in range(1, 26):
        B = build_B_fwd_int(e)
        Bi = build_B_inv_int(e)
        d = 2 * (e + 1)
        P1 = mat_mul_int(Bi, B)
        P2 = mat_mul_int(B, Bi)
        for i in range(d):
            for j in range(d):
                exp = 1 if i == j else 0
                assert P1[i][j] == exp and P2[i][j] == exp
        inv_checked += 1

    pairs_checked = 0
    slices_checked = 0
    sample_atlas = []
    for a in range(1, 13):
        for b in range(2, 13):
            e_in = b - 1
            e_out = a + b - 2
            B_in = build_B_fwd_int(e_in)
            B_out_inv = build_B_inv_int(e_out)
            dim_in = 2 * (e_in + 1)
            dim_out = 2 * (e_out + 1)
            q_in = e_in + 2
            k_in = e_in
            q_out = e_out + 2
            k_out = e_out

            cross_total = 0
            plus_total = 0
            minus_total = 0
            for r in range(a):
                S_r = [[0 for _ in range(dim_in)] for _ in range(dim_out)]
                for i in range(e_in + 1):
                    S_r[i + r][i] = 1
                    S_r[(e_out + 1) + (i + r)][(e_in + 1) + i] = 1
                M_r = mat_mul_int(B_out_inv, mat_mul_int(S_r, B_in))
                # Upper-right block == 0
                for i in range(q_out):
                    for j in range(q_in, dim_in):
                        assert M_r[i][j] == 0
                # Upper-left block == C(a, b+1)
                for i in range(q_out):
                    for j in range(q_in):
                        exp = 1 if i == j + r else 0
                        assert M_r[i][j] == exp
                        plus_total += exp
                # Lower-right block == C(a, b-1)
                for i in range(k_out):
                    for j in range(k_in):
                        exp = 1 if i == j + r else 0
                        assert M_r[q_out + i][q_in + j] == exp
                        minus_total += exp
                # Lower-left cross block == single entry (r+b-1, b) iff r < a-1
                for i in range(k_out):
                    for j in range(q_in):
                        exp = 1 if (r < a - 1 and i == r + b - 1 and j == b) else 0
                        assert M_r[q_out + i][j] == exp
                        cross_total += exp
                slices_checked += 1

            assert plus_total == a * (b + 1)
            assert minus_total == a * (b - 1)
            assert cross_total == a - 1
            pairs_checked += 1
            if (a, b) in ((2, 2), (3, 4), (4, 5), (6, 6), (10, 10), (12, 12)):
                sample_atlas.append({
                    "a": a, "b": b, "dim_in": dim_in, "dim_out": dim_out,
                    "upper_right_nnz": 0, "plus_nnz": plus_total,
                    "minus_nnz": minus_total, "cross_nnz": cross_total,
                })

    return {
        "unimodular_inverses_checked_e_max": inv_checked,
        "ab_pairs_checked": pairs_checked,
        "total_slices_checked": slices_checked,
        "sample_atlas": sample_atlas,
    }


# --- Pillar 3: Prop. 3.1 Fourier Separation & Lemma 4.2 Three-Sector Partition ---

def verify_pillar3_prop31_and_lemma42() -> Dict[str, object]:
    prop31_rows = []
    total_quads = 0
    for M in range(1, 13):
        L = 5 * M
        surv = 0
        w0 = 0
        max_w = 0
        for g in range(1, M + 1):
            for h in range(1, M + 1):
                for u in range(1, M + 1):
                    for v in range(1, M + 1):
                        total_quads += 1
                        phase = u - v + 2 * (g - h)
                        ap = -phase if phase < 0 else phase
                        assert ap <= 3 * (M - 1) < L
                        if phase % L == 0:
                            assert phase == 0
                            surv += 1
                            w = g * g + (h * u - h * h) - h * v
                            assert w == (g - h) * (g - h) and w >= 0
                            if w > max_w:
                                max_w = w
                            if w == 0:
                                assert g == h and u == v
                                w0 += 1
        expected_max_w = ((M - 1) // 2) ** 2
        assert w0 == M * M
        assert max_w == expected_max_w
        prop31_rows.append({
            "M": M, "L": L, "survivors": surv, "weight_zero": w0,
            "exact_max_weight": max_w, "paper_bound_sq": (M - 1) ** 2,
        })

    lem42_pairs = 0
    lem42_monomials = 0
    lem42_samples = []
    for a in range(1, 16):
        for h in range(1, 16):
            B = 3 * h + a - 1
            w0_set = set()
            w1_cnt = 0
            for x in range(a):
                for y in range(B):
                    lem42_monomials += 1
                    wy = 1 if (h <= y <= 2 * h + a - 2) else 0
                    wz = -1 if (h + a - 1 <= x + y <= 2 * h + a - 2) else 0
                    w = wy + wz
                    assert w in (0, 1)
                    if w == 0:
                        w0_set.add((x, y))
                    else:
                        w1_cnt += 1
            # Explicit 3-sector bijection check
            img = set()
            for u in range(a):
                for r in range(h):
                    p0 = (u, r)
                    p1 = (a - 1 - u, h + u + r)
                    p2 = (u, 2 * h + a - 1 + r)
                    for pt in (p0, p1, p2):
                        assert pt not in img
                        img.add(pt)
            assert img == w0_set
            assert len(w0_set) == 3 * a * h
            assert w1_cnt == a * (a - 1)
            lem42_pairs += 1
            if (a, h) in ((2, 1), (3, 2), (5, 4), (8, 8), (15, 15)):
                lem42_samples.append({
                    "a": a, "h": h, "B": B, "total": a * B,
                    "w0_survivors": len(w0_set), "w1_drops": w1_cnt,
                })

    return {
        "prop31_M_checked": 12,
        "prop31_total_quadruples": total_quads,
        "prop31_rows": prop31_rows,
        "lemma42_pairs_checked": lem42_pairs,
        "lemma42_total_monomials": lem42_monomials,
        "lemma42_samples": lem42_samples,
    }


def main() -> int:
    audit = ast_zero_float_audit(Path(__file__))
    assert audit["passed"], f"AST zero-float audit failed: {audit['violations']}"

    p1 = verify_pillar1_envelopes_and_profiles()
    p2 = verify_pillar2_lemma41_conjugation()
    p3 = verify_pillar3_prop31_and_lemma42()

    report = {
        "paper_id": "ARR-2026-5JHSRFTNKG8Z49RC",
        "version": "v2",
        "ast_audit": audit,
        "pillar1_ordered_ring_profiles_and_thresholds": p1,
        "pillar2_lemma41_unimodular_conjugation": p2,
        "pillar3_prop31_and_lemma42_bijections": p3,
        "all_checks_passed": True,
    }
    out_path = ROOT.joinpath("verification_report.json")
    out_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(f"AST_AUDIT: {audit['ast_nodes']} nodes, 0 violations")
    print(f"PILLAR1: 40 envelopes, 4 profile families, 6 exact minimal thresholds a*(t)")
    print(f"PILLAR2: {p2['unimodular_inverses_checked_e_max']} unimodular inverses, {p2['ab_pairs_checked']} (a,b) pairs, {p2['total_slices_checked']} slices")
    print(f"PILLAR3: {p3['prop31_total_quadruples']} Prop.3.1 quads, {p3['lemma42_pairs_checked']} Lem.4.2 pairs ({p3['lemma42_total_monomials']} monomials)")
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
