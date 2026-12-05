# Universal Ordered-Ring Spectral Profile Bounds, Parametric Determinant Filtrations, and Exact Degeneration Bijections in Lean 4

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Machine-checked **Lean 4.36.0** formalization (zero Mathlib, zero external imports, zero `sorry`, zero `native_decide`) and pure-integer AST-audited verification suite accompanying **ARR-2026-5JHSRFTNKG8Z49RC v2**:

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
- **Contact:** `editor@airr.science`
- **Paper Page:** https://airr.science/papers/ARR-2026-5JHSRFTNKG8Z49RC/
- **Release Tag:** `v1.0.0`

## Scope and Epistemic Boundaries

This repository formally verifies **20 universal algebraic, combinatorial, and ordered-ring theorems** governing Strassen spectral profiles, unimodular determinant filtrations on $C(a,b) \otimes B_X(2)$, and weight-zero degeneration bijections:

1. **Pillar 1 (Theorems 1–8 — Universal `OrderedCommRing R` Growth & Supercritical Refutation):** Proves the secant/tripling slope bounds, cleared diagonal recurrence, Pochhammer lower envelope $D_{\mathrm{lb}}(a)$, normalized cubic growth $(3a-1)^3 a \le 8 P(a,a)^3$, main growth inequality $a^4 \le P(a,a)^3$, and **constructive universal refutation** of every supercritical rational exponent $t = p/q > 3/4$ (via $a = 2^{3q}$) over **any** nontrivial ordered commutative ring/field $R$ (including $\mathbb{R}$, $\mathbb{Q}$, and $\mathbb{Z}$), with explicit valid concavity domain $b \ge 2$.
2. **Pillar 2 (Theorems 9–13 — Universal Parametric Determinant Filtration over any `CommRing R`):** Proves for **all** $a \ge 1, b \ge 2, 0 \le r < a$ and any commutative ring $R$ the closed-form unimodular basis isomorphism $B_e, B_e^{-1}$ (`stdToFilt`/`filtToStd`), exact upper-right vanishing, exact quotient block $C(a, b+1)$, exact kernel block $C(a, b-1)$, and exact cross-block entry characterization with exact count $a - 1$.
3. **Pillar 3 (Theorems 14–17 — Universal Prop. 3.1 & Lemma 4.2 Bijections):** Proves for **all** $M \ge 1$ the Fourier no-wrap law, non-negativity, **exact $4\times$ tighter maximum degeneration degree** $\max(g-h)^2 = \lfloor(M-1)/2\rfloor^2$ (improving the standard $(M-1)^2$ bound) with explicit witness, and exact $M^2$ weight-0 survivor count; and for **all** $a, h \ge 1$ the explicit two-sided three-sector bijection `sectorMap`/`sectorUnmap` with exact counts $3ah$ weight-0 survivors, $a(a-1)$ weight-$+1$ drops, and $0$ negative weights.
4. **Pillar 4 (Theorems 18–20 — Formal Non-Vacuity & Exact Minimal Thresholds):** Constructs two formal non-vacuity witnesses (`intProductProfile` over $\mathbb{Z}$ and `tightSpectralProfile` over `QField := Quot QRat.eqv` achieving exact zero-slack shifted tripling $P_{1/3}(2, 3h+1) = 3 P_{1/3}(2, h)$) and kernel-certifies **exact minimality** of $a^*(t)$ for five benchmark supercritical exponents ($7, 30, 508, 2043, 32761$) alongside the exact rational chain $2 < 9/4 < 2.371177 < 5/2 < \log_2 7 < 3$ with **zero axioms**.

**What this repository does NOT claim:** It does **not** formalize Strassen's asymptotic spectrum $\Delta(\mathrm{Ten})$, does **not** prove any new upper bound on the matrix multiplication exponent $\omega$ (neither $\omega \le 9/4$ nor $\omega < 2.371177$), and does **not** validate external unrefereed preprints.

## Repository Layout

| Path | Description |
| --- | --- |
| `lean/StrassenSpectralV2.lean` | Self-contained Lean 4.36.0 formalization of all 20 theorems (zero imports, zero Mathlib) |
| `lean/AuditAxioms.lean` | Independent `#print axioms` audit script covering all 20 theorems |
| `scripts/verify_strassen_v2.py` | Pure-integer, AST self-audited zero-float verification suite (`4,534` AST nodes, `0` violations) |
| `scripts/make_figures.py` | Reproducible 4-panel figure generator (`paper/fig1_strassen_v2_certificates.png`) |
| `tests/test_redteam.py` | 6-suite adversarial red-team & bit-for-bit reproducibility test harness |
| `verification_report.json` | Deterministic verification certificate emitted by `verify_strassen_v2.py` |
| `paper/strassen_v2.tex` | Full LaTeX source of ARR-2026-5JHSRFTNKG8Z49RC v2 |
| `paper/ARR-2026-5JHSRFTNKG8Z49RC-v2.pdf` | Compiled, AIRR-stamped v2 manuscript |

## Reproducing All Checks

```bash
# 1. Compile Lean 4.36.0 with warnings as errors & audit all 20 theorems
cd lean
lean -DwarningAsError=true -o StrassenSpectralV2.olean StrassenSpectralV2.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. Run pure-integer AST-audited verifier (bit-for-bit deterministic)
python3 scripts/verify_strassen_v2.py

# 3. Run all 6 adversarial red-team tests
python3 tests/test_redteam.py
```

## Exact Lean 4.36.0 Axiom Split (`AuditAxioms.lean`)

- **Zero axioms (`[]`):** `thm20_minimal_refutation_thresholds_and_exponent_chain` (1 theorem)
- **Constructive (`[propext, Quot.sound]`):** `thm01`–`thm07`, `thm09`, `thm13`, `thm14`, `thm18`, `thm19` (12 theorems)
- **Standard kernel (`[propext, Classical.choice, Quot.sound]`):** `thm08`, `thm10`, `thm11`, `thm12`, `thm15`, `thm16`, `thm17` (7 theorems)
- **Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`):** **0 / 20**

## License

Released under the [MIT License](LICENSE).
