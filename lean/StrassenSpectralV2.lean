/-!
# StrassenSpectralV2.lean — Standalone Zero-Mathlib Lean 4.36.0 Formalization
# Paper: ARR-2026-5JHSRFTNKG8Z49RC v2
# Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
# License: MIT

Twenty genuine, universally quantified theorems in exact 1-to-1 correspondence with the manuscript:
  - Pillar 1 (Theorems 1–8): Universal OrderedCommRing Spectral Profile Growth Theory (Lemma 5.1
    over ANY nontrivial ordered commutative ring/field R, including R = ℝ and R = ℚ verbatim,
    exact Pochhammer lower envelope, and universal constructive supercritical refutation for every
    rational t = p/q > 3/4).
  - Pillar 2 (Theorems 9–13): Universal Parametric Determinant Filtration & Unimodular Matrix
    Conjugation over ANY CommRing R for arbitrary (a >= 1, b >= 2, r < a) (Lemma 4.1).
  - Pillar 3 (Theorems 14–17): Universal Prop. 3.1 Fourier No-Wrap, Exact-Maximum 4x Degree
    Tightening (with attainability witness) & List-Level M^2 Weight-0 Count; Universal Lemma 4.2
    Three-Sector Disjoint Bijection & Exact 3ah / a(a-1) List-Level Counts.
  - Pillar 4 (Theorems 18–20): Formal Non-Vacuity Witnesses (Int product profile & QField
    zero-slack tight profile P_{1/3}) and Universal Global Minimality of Refutation Thresholds
    a*(t) for all six benchmarks t in {1, 9/10, 5/6, 9/11, 4/5, 7/9} (including a*(7/9)=134,217,715).

Policy: zero Mathlib imports, zero `sorry`, zero `native_decide`, zero `partial`, zero custom axioms,
compiled with `lean -DwarningAsError=true`. Exact kernel axiom footprint audited 20/20 by
`AuditAxioms.lean` (only standard Lean kernel axioms: `propext`, `Quot.sound`, `Classical.choice`).
-/

namespace StrassenSpectralV2

/-! ## Part 0: Abstract Algebraic Structures (`CommRing`, `OrderedCommRing`) -/

class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

variable {R : Type} [CommRing R]

def sub (a b : R) : R := add a (neg b)

def natCast : Nat → R
  | 0 => zero
  | n + 1 => add (natCast n) one

def pow (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem zero_mul (a : R) : mul zero a = zero := by
  have h : add (mul zero a) (mul zero a) = add (mul zero a) zero := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : R) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : neg a = b := by
  have h1 : add a (neg a) = add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : neg (zero : R) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : R) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : R) : sub a a = zero := add_right_neg a

theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem add_sub_cancel (a b : R) : sub (add a b) b = a := by
  unfold sub; rw [add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : add (sub a b) b = a := by
  unfold sub; rw [add_assoc, add_left_neg, add_zero]

theorem sub_add_sub (a b c : R) : add (sub a b) (sub b c) = sub a c := by
  unfold sub
  rw [add_assoc a (neg b) (add b (neg c)), ← add_assoc (neg b) b (neg c), add_left_neg, zero_add]

theorem mul_sub (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem sub_mul (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem natCast_zero : (natCast 0 : R) = zero := rfl

theorem natCast_one : (natCast 1 : R) = one := by
  show add zero one = one
  exact zero_add one

theorem natCast_add (m n : Nat) : (natCast (m + n) : R) = add (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ n ih =>
      show add (natCast (m + n)) one = add (natCast m) (add (natCast n) one)
      rw [ih, add_assoc]

theorem natCast_mul (m n : Nat) : (natCast (m * n) : R) = mul (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, mul_zero]
  | succ n ih =>
      rw [Nat.mul_succ, natCast_add, ih]
      show add (mul (natCast m) (natCast n)) (natCast m) = mul (natCast m) (add (natCast n) one)
      rw [left_distrib, mul_one]

theorem pow_zero (a : R) : pow a 0 = one := rfl

theorem pow_one (a : R) : pow a 1 = a := by
  show mul one a = a
  exact one_mul a

theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ n ih =>
      show mul (pow a (m + n)) a = mul (pow a m) (mul (pow a n) a)
      rw [ih, mul_assoc]

theorem mul_pow (a b : R) (n : Nat) : pow (mul a b) n = mul (pow a n) (pow b n) := by
  induction n with
  | zero => simp [pow, one_mul]
  | succ n ih =>
      show mul (pow (mul a b) n) (mul a b) = mul (mul (pow a n) a) (mul (pow b n) b)
      rw [ih]
      calc mul (mul (pow a n) (pow b n)) (mul a b)
          = mul (pow a n) (mul (pow b n) (mul a b)) := by rw [mul_assoc]
        _ = mul (pow a n) (mul a (mul (pow b n) b)) := by
            rw [← mul_assoc (pow b n) a b, mul_comm (pow b n) a, mul_assoc a (pow b n) b]
        _ = mul (mul (pow a n) a) (mul (pow b n) b) := by rw [← mul_assoc]

theorem pow_mul (a : R) (m n : Nat) : pow a (m * n) = pow (pow a m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.mul_succ, pow_add, ih]
      rfl

theorem natCast_pow (m n : Nat) : (natCast (m ^ n) : R) = pow (natCast m) n := by
  induction n with
  | zero => exact natCast_one
  | succ n ih =>
      rw [Nat.pow_succ, natCast_mul, ih]
      rfl

theorem add_right_comm (a b c : R) : add (add a b) c = add (add a c) b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem add_add_add_comm (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem mul_right_comm (a b c : R) : mul (mul a b) c = mul (mul a c) b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]

theorem mul_left_comm (a b c : R) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

end CommRing

/-- Nontrivial ordered commutative ring (satisfied verbatim by `ℝ`, `ℚ`, `ℤ`, and every ordered field). -/
class OrderedCommRing (R : Type) extends CommRing R where
  le : R → R → Prop
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  zero_le_one : le zero one
  not_one_le_zero : ¬ le one zero
  add_le_add_left : ∀ {a b : R} (c : R), le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b : R}, le zero a → le zero b → le zero (mul a b)
  cancel_nat_pos : ∀ (k : Nat) {a b : R}, 1 ≤ k →
    le (mul (CommRing.natCast k) a) (mul (CommRing.natCast k) b) → le a b

namespace OrderedCommRing

open CommRing

variable {R : Type} [OrderedCommRing R]

theorem add_le_add_right {a b : R} (c : R) (h : le a b) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left c h

theorem add_le_add {a b c d : R} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) :=
  le_trans (add_le_add_right c hab) (add_le_add_left b hcd)

theorem sub_nonneg_of_le {a b : R} (h : le a b) : le zero (sub b a) := by
  have h1 := add_le_add_right (neg a) h
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : le zero (sub b a)) : le a b := by
  have h1 := add_le_add_right a h
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_le_sub_right {a b : R} (h : le a b) (c : R) : le (sub a c) (sub b c) :=
  add_le_add_right (neg c) h

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : le zero c) (hab : le a b) :
    le (mul c a) (mul c b) := by
  have hdiff : le zero (sub b a) := sub_nonneg_of_le hab
  have hmul : le zero (mul c (sub b a)) := mul_nonneg hc hdiff
  rw [mul_sub] at hmul
  exact le_of_sub_nonneg hmul

theorem mul_le_mul_of_nonneg_right {a b c : R} (hab : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

theorem mul_le_mul_nonneg {a b c d : R}
    (ha : le zero a) (hc : le zero c) (hab : le a b) (hcd : le c d) :
    le (mul a c) (mul b d) :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left (le_trans ha hab) hcd)

theorem pow_nonneg {a : R} (ha : le zero a) : ∀ n : Nat, le zero (pow a n)
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_le_pow_of_nonneg {a b : R} (ha : le zero a) (hab : le a b) :
    ∀ n : Nat, le (pow a n) (pow b n)
  | 0 => le_refl one
  | n + 1 => mul_le_mul_nonneg (pow_nonneg ha n) ha (pow_le_pow_of_nonneg ha hab n) hab

theorem natCast_nonneg : ∀ n : Nat, le (zero : R) (natCast n)
  | 0 => le_refl zero
  | n + 1 => by
      show le zero (add (natCast n) one)
      have h := add_le_add (natCast_nonneg n) zero_le_one
      rw [zero_add] at h
      exact h

theorem one_le_natCast_of_pos : ∀ {n : Nat}, 1 ≤ n → le (one : R) (natCast n)
  | 0, h => False.elim (by omega)
  | 1, _ => by rw [natCast_one]; exact le_refl one
  | n + 2, _ => by
      have ih : le (one : R) (natCast (n + 1)) := one_le_natCast_of_pos (by omega)
      show le one (add (natCast (n + 1)) one)
      have h := add_le_add ih zero_le_one
      rw [add_zero] at h
      exact le_trans ih (by
        have h2 : le (add (natCast (n + 1) : R) zero) (add (natCast (n + 1)) one) :=
          add_le_add_left (natCast (n + 1)) zero_le_one
        rw [add_zero] at h2
        exact h2)

theorem natCast_mono {m n : Nat} (h : m ≤ n) : le (natCast m : R) (natCast n) := by
  have heq : n = m + (n - m) := by omega
  rw [heq, natCast_add]
  have hnn : le zero (natCast (n - m) : R) := natCast_nonneg (n - m)
  have h1 := add_le_add_left (natCast m : R) hnn
  rw [add_zero] at h1
  exact h1

theorem le_of_natCast_le {m n : Nat} (h : le (natCast m : R) (natCast n)) : m ≤ n := by
  by_cases hmn : m ≤ n
  · exact hmn
  · have hpos : 1 ≤ m - n := by omega
    have heq : m = n + (m - n) := by omega
    rw [heq, natCast_add] at h
    have h1 := add_le_add_left (neg (natCast n : R)) h
    rw [← add_assoc, add_left_neg, zero_add] at h1
    have h2 : le (one : R) zero := le_trans (one_le_natCast_of_pos (R := R) hpos) h1
    exact False.elim (not_one_le_zero h2)

end OrderedCommRing

/-! ## Part 1: Universal Ordered-Ring Spectral Profile Growth Theory (Theorems 1–8) -/

open CommRing OrderedCommRing

/-- Abstract Strassen spectral profile valued in ANY nontrivial ordered commutative ring/field `R`
    (instantiating directly to `ℝ`, `ℚ`, or any ordered extension field), with explicit valid
    concavity domain `2 ≤ b` preventing vacuity at `a = b = 1`. -/
structure SpectralProfile (R : Type) [OrderedCommRing R] where
  P : Nat → Nat → R
  nonneg : ∀ a b, 1 ≤ a → 1 ≤ b → le zero (P a b)
  symm : ∀ a b, 1 ≤ a → 1 ≤ b → P a b = P b a
  base : ∀ b, 1 ≤ b → P 1 b = natCast b
  concave : ∀ a b, 1 ≤ a → 2 ≤ b →
    le (add (P a (b + 1)) (P a (b - 1))) (add (P a b) (P a b))
  triple : ∀ a h, 1 ≤ a → 1 ≤ h →
    le (mul (natCast 3) (P a h)) (P a (3 * h + a - 1))

def delta {R : Type} [OrderedCommRing R] (sp : SpectralProfile R) (a h : Nat) : R :=
  sub (sp.P a (h + 1)) (sp.P a h)

private theorem delta_step_antitone {R : Type} [OrderedCommRing R]
    (sp : SpectralProfile R) (a b : Nat) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    le (delta sp a b) (delta sp a (b - 1)) := by
  have hc := sp.concave a b ha hb
  have hsub : b - 1 + 1 = b := by omega
  unfold delta
  rw [hsub]
  -- hc : P(a, b+1) + P(a, b-1) ≤ P(a, b) + P(a, b)
  have h1 := add_le_add_right (add (neg (sp.P a b)) (neg (sp.P a (b - 1)))) hc
  have eL : add (add (sp.P a (b + 1)) (sp.P a (b - 1))) (add (neg (sp.P a b)) (neg (sp.P a (b - 1)))) =
            sub (sp.P a (b + 1)) (sp.P a b) := by
    unfold sub
    rw [add_add_add_comm, add_right_neg, add_zero]
  have eR : add (add (sp.P a b) (sp.P a b)) (add (neg (sp.P a b)) (neg (sp.P a (b - 1)))) =
            sub (sp.P a b) (sp.P a (b - 1)) := by
    unfold sub
    rw [add_add_add_comm, add_right_neg, zero_add]
  rw [eL, eR] at h1
  exact h1

/-- Theorem 1 (Lem. 5.1, universal over any `OrderedCommRing R`):
    Discrete concavity forces increments `Δ_{a, h} = P(a, h+1) - P(a, h)` to be antitone in `h`:
    for all `a ≥ 1`, `h ≥ 1`, and `k : Nat`, `Δ_{a, h + k} ≤ Δ_{a, h}`. -/
theorem thm01_increments_antitone {R : Type} [OrderedCommRing R]
    (sp : SpectralProfile R) (a h : Nat) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    ∀ k : Nat, le (delta sp a (h + k)) (delta sp a h)
  | 0 => le_refl _
  | k + 1 => by
      have ih := thm01_increments_antitone sp a h ha hh k
      have hstep := delta_step_antitone sp a (h + k + 1) ha (by omega)
      have hsub : h + k + 1 - 1 = h + k := by omega
      rw [hsub] at hstep
      exact le_trans hstep ih

/-- Theorem 2 (Lem. 5.1, universal over any `OrderedCommRing R`):
    Inductive telescoping secant upper bound: for all `a ≥ 1`, `h ≥ 1`, and `m : Nat`,
    `P(a, h + m) - P(a, h) ≤ m · Δ_{a, h}`. -/
theorem thm02_secant_upper_bound {R : Type} [OrderedCommRing R]
    (sp : SpectralProfile R) (a h : Nat) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    ∀ m : Nat, le (sub (sp.P a (h + m)) (sp.P a h)) (mul (natCast m) (delta sp a h))
  | 0 => by
      have h0 : h + 0 = h := by omega
      rw [h0, sub_self, natCast_zero, zero_mul]
      exact le_refl zero
  | m + 1 => by
      have ih := thm02_secant_upper_bound sp a h ha hh m
      have hinc := thm01_increments_antitone sp a h ha hh m
      have hsum := add_le_add ih hinc
      have htele : add (sub (sp.P a (h + m)) (sp.P a h)) (delta sp a (h + m)) =
                   sub (sp.P a (h + (m + 1))) (sp.P a h) := by
        unfold delta
        have hidx : h + m + 1 = h + (m + 1) := by omega
        rw [hidx, add_comm]
        exact sub_add_sub (sp.P a (h + (m + 1))) (sp.P a (h + m)) (sp.P a h)
      have hrhs : add (mul (natCast m) (delta sp a h)) (delta sp a h) =
                  mul (natCast (m + 1)) (delta sp a h) := by
        show add (mul (natCast m) (delta sp a h)) (delta sp a h) =
             mul (add (natCast m) one) (delta sp a h)
        rw [right_distrib, one_mul]
      rw [htele, hrhs] at hsum
      exact hsum

/-- Theorem 3 (Lem. 5.1, universal over any `OrderedCommRing R` and ALL `a, h ≥ 1`):
    Shifted tripling plus discrete concavity yields the cleared general slope floor
    `2 · P(a, h) ≤ (2h + a - 1) · Δ_{a, h}` and its division-free multiplicative form
    `(2h + a + 1) · P(a, h) ≤ (2h + a - 1) · P(a, h + 1)`. -/
theorem thm03_tripling_slope_bound {R : Type} [OrderedCommRing R]
    (sp : SpectralProfile R) (a h : Nat) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    le (mul (natCast 2) (sp.P a h)) (mul (natCast (2 * h + a - 1)) (delta sp a h)) ∧
    le (mul (natCast (2 * h + a + 1)) (sp.P a h)) (mul (natCast (2 * h + a - 1)) (sp.P a (h + 1))) := by
  have htrip := sp.triple a h ha hh
  have hsec := thm02_secant_upper_bound sp a h ha hh (2 * h + a - 1)
  have hidx : h + (2 * h + a - 1) = 3 * h + a - 1 := by omega
  rw [hidx] at hsec
  have h2 : le (mul (natCast 2) (sp.P a h)) (sub (sp.P a (3 * h + a - 1)) (sp.P a h)) := by
    have hsub := sub_le_sub_right htrip (sp.P a h)
    have h3 : sub (mul (natCast 3) (sp.P a h)) (sp.P a h) = mul (natCast 2) (sp.P a h) := by
      have h21 : (natCast 3 : R) = add (natCast 2) one := rfl
      rw [h21, right_distrib, one_mul, add_sub_cancel]
    rw [h3] at hsub
    exact hsub
  have hdiff : le (mul (natCast 2) (sp.P a h)) (mul (natCast (2 * h + a - 1)) (delta sp a h)) :=
    le_trans h2 hsec
  refine ⟨hdiff, ?_⟩
  have hadd := add_le_add_left (mul (natCast (2 * h + a - 1)) (sp.P a h)) hdiff
  have hL : add (mul (natCast (2 * h + a - 1)) (sp.P a h)) (mul (natCast 2) (sp.P a h)) =
            mul (natCast (2 * h + a + 1)) (sp.P a h) := by
    rw [← right_distrib, ← natCast_add]
    have hn : 2 * h + a - 1 + 2 = 2 * h + a + 1 := by omega
    rw [hn]
  have hR : add (mul (natCast (2 * h + a - 1)) (sp.P a h)) (mul (natCast (2 * h + a - 1)) (delta sp a h)) =
            mul (natCast (2 * h + a - 1)) (sp.P a (h + 1)) := by
    rw [← left_distrib]
    unfold delta
    rw [add_comm, sub_add_cancel]
  rw [hL, hR] at hadd
  exact hadd

/-- Theorem 4 (Lem. 5.1, Eqs. (5.1)–(5.2), universal over any `OrderedCommRing R` without division):
    For all `a ≥ 2`, `(3a - 1)(3a - 2) · P(a - 1, a - 1) ≤ (3a - 4)(3a - 3) · P(a, a)`,
    equivalently `(1 + 1/(3(a - 1))) H_{a - 1} ≤ H_a` for `H_a = 2 P(a, a) / (3a - 1)`. -/
theorem thm04_diagonal_step_recurrence {R : Type} [OrderedCommRing R]
    (sp : SpectralProfile R) (a : Nat) (ha : 2 ≤ a) :
    le (mul (natCast ((3 * a - 1) * (3 * a - 2))) (sp.P (a - 1) (a - 1)))
       (mul (natCast ((3 * a - 4) * (3 * a - 3))) (sp.P a a)) := by
  have hsp1 := (thm03_tripling_slope_bound sp (a - 1) (a - 1) (by omega) (by omega)).1
  have hsp2 := (thm03_tripling_slope_bound sp a a (by omega) (by omega)).1
  have heq2 : 2 * a + a - 1 = 3 * a - 1 := by omega
  rw [heq2] at hsp2
  have hdec := delta_step_antitone sp a a (by omega) ha
  have hsp2' : le (mul (natCast 2) (sp.P a a)) (mul (natCast (3 * a - 1)) (delta sp a (a - 1))) :=
    le_trans hsp2 (mul_le_mul_of_nonneg_left (natCast_nonneg _) hdec)
  have heq1 : 2 * (a - 1) + (a - 1) - 1 = 3 * a - 4 := by omega
  rw [heq1] at hsp1
  have hm1 := mul_le_mul_of_nonneg_left (natCast_nonneg (3 * a - 1)) hsp1
  have hm2 := mul_le_mul_of_nonneg_left (natCast_nonneg (3 * a - 4)) hsp2'
  have hsum := add_le_add hm1 hm2
  -- Simplify RHS: (3a-1)(3a-4) * (delta(a-1, a-1) + delta(a, a-1)) = (3a-1)(3a-4) * (P(a,a) - P(a-1,a-1))
  have htele : add (delta sp (a - 1) (a - 1)) (delta sp a (a - 1)) =
               sub (sp.P a a) (sp.P (a - 1) (a - 1)) := by
    unfold delta
    have ha1 : a - 1 + 1 = a := by omega
    rw [ha1, sp.symm (a - 1) a (by omega) (by omega), add_comm]
    exact sub_add_sub (sp.P a a) (sp.P a (a - 1)) (sp.P (a - 1) (a - 1))
  let p : Nat := 3 * a - 4
  let q : Nat := 3 * a - 1
  let X : R := sp.P (a - 1) (a - 1)
  let Y : R := sp.P a a
  have hsum' : le (add (mul (natCast (2 * q)) X) (mul (natCast (2 * p)) Y))
                  (sub (mul (natCast (q * p)) Y) (mul (natCast (q * p)) X)) := by
    have eL1 : mul (natCast q) (mul (natCast 2) X) = mul (natCast (2 * q)) X := by
      rw [← mul_assoc, ← natCast_mul, Nat.mul_comm q 2]
    have eL2 : mul (natCast p) (mul (natCast 2) Y) = mul (natCast (2 * p)) Y := by
      rw [← mul_assoc, ← natCast_mul, Nat.mul_comm p 2]
    have eR : add (mul (natCast q) (mul (natCast p) (delta sp (a - 1) (a - 1))))
                  (mul (natCast p) (mul (natCast q) (delta sp a (a - 1)))) =
              sub (mul (natCast (q * p)) Y) (mul (natCast (q * p)) X) := by
      rw [← mul_assoc (natCast q) (natCast p), ← mul_assoc (natCast p) (natCast q),
          ← natCast_mul q p, ← natCast_mul p q, Nat.mul_comm p q, ← left_distrib, htele, mul_sub]
    rw [eL1, eL2, eR] at hsum
    exact hsum
  -- Move (q*p)*X left and (2*p)*Y right
  have hmove := add_le_add_right (sub (mul (natCast (q * p)) X) (mul (natCast (2 * p)) Y)) hsum'
  have eL : add (add (mul (natCast (2 * q)) X) (mul (natCast (2 * p)) Y))
                (sub (mul (natCast (q * p)) X) (mul (natCast (2 * p)) Y)) =
            mul (natCast (q * (3 * a - 2))) X := by
    unfold sub
    rw [add_add_add_comm, add_right_neg, add_zero, ← right_distrib, ← natCast_add]
    have hnat : 2 * q + q * p = q * (3 * a - 2) := by
      dsimp only [p, q]
      have hstep : 3 * a - 2 = (3 * a - 4) + 2 := by omega
      rw [hstep, Nat.mul_add]; omega
    rw [hnat]
  have eR : add (sub (mul (natCast (q * p)) Y) (mul (natCast (q * p)) X))
                (sub (mul (natCast (q * p)) X) (mul (natCast (2 * p)) Y)) =
            mul (natCast (p * (3 * a - 3))) Y := by
    have hsub1 := sub_add_sub (mul (natCast (q * p)) Y) (mul (natCast (q * p)) X) (mul (natCast (2 * p)) Y)
    rw [hsub1]
    have hnat : q * p = p * (3 * a - 3) + 2 * p := by
      dsimp only [p, q]
      have hstep : 3 * a - 1 = (3 * a - 3) + 2 := by omega
      rw [hstep, Nat.add_mul, Nat.mul_comm (3 * a - 3) p]
    rw [hnat, natCast_add, right_distrib, add_sub_cancel]
  rw [eL, eR] at hmove
  exact hmove

/-- Exact Pochhammer numerator `∏_{m=1}^{a-1} (3m + 1)` and denominator `∏_{m=1}^{a-1} (3m)`. -/
def envNum : Nat → Nat
  | 0 => 1
  | 1 => 1
  | m + 2 => (3 * (m + 1) + 1) * envNum (m + 1)

def envDen : Nat → Nat
  | 0 => 1
  | 1 => 1
  | m + 2 => (3 * (m + 1)) * envDen (m + 1)

/-- Theorem 5 (Lem. 5.1, universal exact lower envelope over any `OrderedCommRing R`):
    For all `a ≥ 1`, `(3a - 1) · ∏_{m=1}^{a-1} (3m + 1) ≤ 2 · (∏_{m=1}^{a-1} 3m) · P(a, a)`. -/
theorem thm05_exact_lower_envelope {R : Type} [OrderedCommRing R]
    (sp : SpectralProfile R) :
    ∀ a : Nat, 1 ≤ a →
      le (natCast ((3 * a - 1) * envNum a)) (mul (natCast (2 * envDen a)) (sp.P a a))
  | 0, h => False.elim (by omega)
  | 1, _ => by
      simp only [envNum, envDen, sp.base 1 (by omega), natCast_one, mul_one]
      exact le_refl _
  | m + 2, _ => by
      have ih := thm05_exact_lower_envelope sp (m + 1) (by omega)
      have hstep := thm04_diagonal_step_recurrence sp (m + 2) (by omega)
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub] at hstep
      let k := m + 1
      have h1 : 3 * (m + 2) - 1 = 3 * k + 2 := by omega
      have h2 : 3 * (m + 2) - 2 = 3 * k + 1 := by omega
      have h3 : 3 * (m + 2) - 3 = 3 * k := by omega
      have h4 : 3 * (m + 2) - 4 = 3 * k - 1 := by omega
      rw [h1, h2, h3, h4] at hstep
      have hmul := mul_le_mul_of_nonneg_left (natCast_nonneg (R := R) ((3 * k + 2) * (3 * k + 1))) ih
      have hmid : le (mul (natCast ((3 * k + 2) * (3 * k + 1))) (mul (natCast (2 * envDen k)) (sp.P k k)))
                     (mul (natCast (3 * k - 1)) (mul (natCast (2 * envDen (k + 1))) (sp.P (k + 1) (k + 1)))) := by
        have hlift := mul_le_mul_of_nonneg_left (natCast_nonneg (R := R) (2 * envDen k)) hstep
        have eL : mul (natCast (2 * envDen k)) (mul (natCast ((3 * k + 2) * (3 * k + 1))) (sp.P k k)) =
                  mul (natCast ((3 * k + 2) * (3 * k + 1))) (mul (natCast (2 * envDen k)) (sp.P k k)) :=
          mul_left_comm _ _ _
        have eR : mul (natCast (2 * envDen k)) (mul (natCast ((3 * k - 1) * (3 * k))) (sp.P (k + 1) (k + 1))) =
                  mul (natCast (3 * k - 1)) (mul (natCast (2 * envDen (k + 1))) (sp.P (k + 1) (k + 1))) := by
          rw [← mul_assoc, ← mul_assoc, ← natCast_mul, ← natCast_mul]
          have hden : envDen (k + 1) = (3 * k) * envDen k := rfl
          rw [hden]
          have hnat : 2 * envDen k * ((3 * k - 1) * (3 * k)) = (3 * k - 1) * (2 * (3 * k * envDen k)) := by
            have c1 : 2 * envDen k * ((3 * k - 1) * (3 * k)) = (3 * k - 1) * (2 * (3 * k) * envDen k) := by
              rw [Nat.mul_comm (3 * k - 1) (3 * k), ← Nat.mul_assoc, Nat.mul_comm (2 * envDen k * (3 * k)) (3 * k - 1)]
              have c2 : 2 * envDen k * (3 * k) = 2 * (3 * k) * envDen k := by
                rw [Nat.mul_assoc, Nat.mul_comm (envDen k) (3 * k), ← Nat.mul_assoc]
              rw [c2]
            rw [c1, Nat.mul_assoc 2 (3 * k) (envDen k)]
          rw [hnat]
        rw [eL, eR] at hlift
        exact hlift
      have hcomb := le_trans hmul hmid
      have eLeft : mul (natCast ((3 * k + 2) * (3 * k + 1)) : R) (natCast ((3 * k - 1) * envNum k)) =
                   mul (natCast (3 * k - 1)) (natCast ((3 * k + 2) * envNum (k + 1))) := by
        rw [← natCast_mul, ← natCast_mul]
        have hnum : envNum (k + 1) = (3 * k + 1) * envNum k := rfl
        rw [hnum]
        have hnat : (3 * k + 2) * (3 * k + 1) * ((3 * k - 1) * envNum k) =
                    (3 * k - 1) * ((3 * k + 2) * ((3 * k + 1) * envNum k)) := by
          rw [Nat.mul_assoc (3 * k + 2) (3 * k + 1), Nat.mul_comm (3 * k - 1) (envNum k),
              ← Nat.mul_assoc ((3 * k + 1)), Nat.mul_comm ((3 * k + 1) * envNum k) (3 * k - 1),
              ← Nat.mul_assoc, Nat.mul_comm (3 * k + 2) (3 * k - 1), Nat.mul_assoc]
        rw [hnat]
      rw [eLeft] at hcomb
      have hfin := cancel_nat_pos (3 * k - 1) (by omega) hcomb
      have hidx : 3 * (m + 2) - 1 = 3 * k + 2 := by omega
      rw [hidx]
      exact hfin

private theorem nat_cubic_step (m : Nat) (hm : 1 ≤ m) :
    (3 * m) ^ 3 * (m + 1) ≤ (3 * m + 1) ^ 3 * m := by
  have h1 : (3 * m) ^ 3 = 27 * (m * m * m) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have e1 : 3 * m * (3 * m) * (3 * m) = (3 * 3 * 3) * (m * m * m) := by ac_rfl
    exact e1
  have h2 : (3 * m + 1) ^ 3 = 27 * (m * m * m) + 27 * (m * m) + 9 * m + 1 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have sq : (3 * m + 1) * (3 * m + 1) = 9 * (m * m) + 6 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have c1 : 3 * m * (3 * m) = 9 * (m * m) := by
        have e : 3 * m * (3 * m) = (3 * 3) * (m * m) := by ac_rfl
        exact e
      omega
    rw [sq, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have c1 : 9 * (m * m) * (3 * m) = 27 * (m * m * m) := by
      have e : 9 * (m * m) * (3 * m) = (9 * 3) * (m * m * m) := by ac_rfl
      exact e
    have c2 : 6 * m * (3 * m) = 18 * (m * m) := by
      have e : 6 * m * (3 * m) = (6 * 3) * (m * m) := by ac_rfl
      exact e
    omega
  rw [h1, h2, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have c3 : 27 * (m * m * m) * m = 27 * (m * m * m * m) := by ac_rfl
  have c4 : 27 * (m * m) * m = 27 * (m * m * m) := by ac_rfl
  have c5 : 9 * m * m = 9 * (m * m) := by ac_rfl
  omega

/-- Theorem 6 (Lem. 5.1, universal over any `OrderedCommRing R`):
    Normalized cubic growth `(3a - 1)^3 · a ≤ 8 · P(a, a)^3` (i.e. `H_a^3 ≥ a`) for ALL `a ≥ 1`. -/
theorem thm06_normalized_cube_growth {R : Type} [OrderedCommRing R]
    (sp : SpectralProfile R) :
    ∀ a : Nat, 1 ≤ a →
      le (natCast ((3 * a - 1) ^ 3 * a)) (mul (natCast 8) (pow (sp.P a a) 3))
  | 0, h => False.elim (by omega)
  | 1, _ => by
      have hb := sp.base 1 (by omega)
      rw [hb, natCast_one]
      have hp : pow (one : R) 3 = one := by simp [pow, one_mul]
      rw [hp, mul_one]
      exact le_refl _
  | m + 2, _ => by
      let k := m + 1
      have ih := thm06_normalized_cube_growth sp k (by omega)
      have hstep := thm04_diagonal_step_recurrence sp (k + 1) (by omega)
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hstep
      have h1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
      have h2 : 3 * (k + 1) - 2 = 3 * k + 1 := by omega
      have h3 : 3 * (k + 1) - 3 = 3 * k := by omega
      have h4 : 3 * (k + 1) - 4 = 3 * k - 1 := by omega
      rw [h1, h2, h3, h4] at hstep
      have hnnL : le zero (mul (natCast ((3 * k + 2) * (3 * k + 1))) (sp.P k k)) :=
        mul_nonneg (natCast_nonneg _) (sp.nonneg k k (by omega) (by omega))
      have hcu := pow_le_pow_of_nonneg hnnL hstep 3
      rw [mul_pow, mul_pow, ← natCast_pow, ← natCast_pow] at hcu
      -- Multiply hcu by 8: 8 * ((3k+2)(3k+1))^3 * D_k^3 ≤ 8 * ((3k-1)(3k))^3 * D_{k+1}^3
      have hcu8 := mul_le_mul_of_nonneg_left (natCast_nonneg (R := R) 8) hcu
      -- Multiply IH by ((3k+2)(3k+1))^3:
      have hih := mul_le_mul_of_nonneg_left (natCast_nonneg (R := R) (((3 * k + 2) * (3 * k + 1)) ^ 3)) ih
      have eMid : mul (natCast (((3 * k + 2) * (3 * k + 1)) ^ 3)) (mul (natCast 8) (pow (sp.P k k) 3)) =
                  mul (natCast 8) (mul (natCast (((3 * k + 2) * (3 * k + 1)) ^ 3)) (pow (sp.P k k) 3)) :=
        mul_left_comm _ _ _
      rw [eMid] at hih
      have hchain := le_trans hih hcu8
      -- Compare ((3k-1)*(3k))^3 * ((3k+2)^3 * (k+1)) ≤ ((3k+2)*(3k+1))^3 * ((3k-1)^3 * k)
      have hcub := nat_cubic_step k (by omega)
      have hnat_ineq : ((3 * k - 1) * (3 * k)) ^ 3 * ((3 * k + 2) ^ 3 * (k + 1)) ≤
                       ((3 * k + 2) * (3 * k + 1)) ^ 3 * ((3 * k - 1) ^ 3 * k) := by
        rw [Nat.mul_pow (3 * k - 1) (3 * k) 3, Nat.mul_pow (3 * k + 2) (3 * k + 1) 3]
        have hmul_c := Nat.mul_le_mul_left ((3 * k - 1) ^ 3 * (3 * k + 2) ^ 3) hcub
        have e1 : (3 * k - 1) ^ 3 * (3 * k) ^ 3 * ((3 * k + 2) ^ 3 * (k + 1)) =
                  (3 * k - 1) ^ 3 * (3 * k + 2) ^ 3 * ((3 * k) ^ 3 * (k + 1)) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc ((3 * k) ^ 3), Nat.mul_comm ((3 * k) ^ 3) ((3 * k + 2) ^ 3),
              Nat.mul_assoc ((3 * k + 2) ^ 3), ← Nat.mul_assoc]
        have e2 : (3 * k + 2) ^ 3 * (3 * k + 1) ^ 3 * ((3 * k - 1) ^ 3 * k) =
                  (3 * k - 1) ^ 3 * (3 * k + 2) ^ 3 * ((3 * k + 1) ^ 3 * k) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc ((3 * k + 1) ^ 3), Nat.mul_comm ((3 * k + 1) ^ 3) ((3 * k - 1) ^ 3),
              Nat.mul_assoc ((3 * k - 1) ^ 3), ← Nat.mul_assoc,
              Nat.mul_comm ((3 * k + 2) ^ 3) ((3 * k - 1) ^ 3)]
        rw [e1, e2]; exact hmul_c
      have hleft : le (mul (natCast (((3 * k - 1) * (3 * k)) ^ 3) : R) (natCast ((3 * k + 2) ^ 3 * (k + 1))))
                      (mul (natCast (((3 * k + 2) * (3 * k + 1)) ^ 3)) (natCast ((3 * k - 1) ^ 3 * k))) := by
        rw [← natCast_mul, ← natCast_mul]
        exact natCast_mono hnat_ineq
      have htot := le_trans hleft hchain
      have eRight : mul (natCast 8) (mul (natCast (((3 * k - 1) * (3 * k)) ^ 3)) (pow (sp.P (k + 1) (k + 1)) 3)) =
                    mul (natCast (((3 * k - 1) * (3 * k)) ^ 3)) (mul (natCast 8) (pow (sp.P (k + 1) (k + 1)) 3)) :=
        mul_left_comm _ _ _
      rw [eRight] at htot
      have hpos : 1 ≤ ((3 * k - 1) * (3 * k)) ^ 3 :=
        Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
      have hfin := cancel_nat_pos (((3 * k - 1) * (3 * k)) ^ 3) hpos htot
      have hidx : 3 * (m + 2) - 1 = 3 * k + 2 := by omega
      rw [hidx]
      exact hfin

/-- Theorem 7 (MAIN UNIVERSAL LEMMA 5.1 OVER ANY `OrderedCommRing R`, INCLUDING `ℝ` AND `ℚ`):
    For EVERY nontrivial ordered commutative ring/field `R`, EVERY `sp : SpectralProfile R`,
    and EVERY `a ≥ 1`, `a^4 ≤ P(a, a)^3`. -/
theorem thm07_main_lemma51_ordered_ring {R : Type} [OrderedCommRing R]
    (sp : SpectralProfile R) (a : Nat) (ha : 1 ≤ a) :
    le (natCast (a ^ 4)) (pow (sp.P a a) 3) := by
  have h6 := thm06_normalized_cube_growth sp a ha
  have h2a : 2 * a ≤ 3 * a - 1 := by omega
  have hpow : (2 * a) ^ 3 ≤ (3 * a - 1) ^ 3 := Nat.pow_le_pow_left h2a 3
  have hmul : 8 * a ^ 4 ≤ (3 * a - 1) ^ 3 * a := by
    have e8 : 8 * a ^ 4 = (2 * a) ^ 3 * a := by
      rw [Nat.mul_pow 2 a 3]
      have e23 : 2 ^ 3 = 8 := rfl
      rw [e23, Nat.mul_assoc, ← Nat.pow_succ]
    rw [e8]
    exact Nat.mul_le_mul_right a hpow
  have h8 : le (mul (natCast 8) (natCast (a ^ 4))) (mul (natCast 8) (pow (sp.P a a) 3)) := by
    rw [← natCast_mul]
    exact le_trans (natCast_mono hmul) h6
  exact cancel_nat_pos 8 (by omega) h8

/-- Theorem 8 (UNIVERSAL SUPERCRITICAL REFUTATION OVER ANY `OrderedCommRing R`, INCLUDING `ℝ`):
    For ANY rational exponent `t = p / q > 3 / 4` (`1 ≤ q`, `3 * q < 4 * p`), NO `SpectralProfile R`
    can satisfy the interpolation upper bound `P(a, a)^p ≤ (2a - 1)^q` for all `a ≥ 1`
    (proved constructively via the explicit universal contradiction witness `a = 2^(3q)`). -/
theorem thm08_universal_supercritical_refutation {R : Type} [OrderedCommRing R]
    (sp : SpectralProfile R) (p q : Nat) (hq : 1 ≤ q) (hsuper : 3 * q < 4 * p)
    (hinterp : ∀ a : Nat, 1 ≤ a → le (pow (sp.P a a) p) (natCast ((2 * a - 1) ^ q))) :
    False := by
  let a : Nat := 2 ^ (3 * q)
  have ha1 : 1 ≤ a := Nat.pow_pos (by omega : 0 < 2)
  have h7 := thm07_main_lemma51_ordered_ring sp a ha1
  have h7p := pow_le_pow_of_nonneg (natCast_nonneg (a ^ 4)) h7 p
  rw [← natCast_pow, ← pow_mul, ← Nat.pow_mul] at h7p
  have hi := hinterp a ha1
  have hi3 := pow_le_pow_of_nonneg (pow_nonneg (sp.nonneg a a ha1 ha1) p) hi 3
  rw [← pow_mul, ← natCast_pow, ← Nat.pow_mul] at hi3
  rw [Nat.mul_comm p 3, Nat.mul_comm q 3] at hi3
  have hcomb : le (natCast (a ^ (4 * p)) : R) (natCast ((2 * a - 1) ^ (3 * q))) :=
    le_trans h7p hi3
  have hnat : a ^ (4 * p) ≤ (2 * a - 1) ^ (3 * q) := le_of_natCast_le hcomb
  -- Strict contradiction: (2a - 1)^(3q) < (2a)^(3q) = 2^(3q) * a^(3q) = a^(3q + 1) ≤ a^(4p)
  have hlt1 : (2 * a - 1) ^ (3 * q) < (2 * a) ^ (3 * q) := by
    have hlt_base : 2 * a - 1 < 2 * a := by omega
    have hpos_exp : 0 < 3 * q := by omega
    have aux : ∀ k : Nat, 1 ≤ k → (2 * a - 1) ^ k < (2 * a) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
          cases k with
          | zero => simpa using hlt_base
          | succ k' =>
              have hk' := ih (by omega)
              rw [Nat.pow_succ, Nat.pow_succ]
              exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk' (by omega))
                (Nat.mul_le_mul_left _ (by omega))
    exact aux (3 * q) (by omega)
  have heq2 : (2 * a) ^ (3 * q) = a ^ (3 * q + 1) := by
    rw [Nat.mul_pow 2 a (3 * q)]
    show a * a ^ (3 * q) = a ^ (3 * q + 1)
    rw [Nat.pow_succ, Nat.mul_comm]
  have hle3 : a ^ (3 * q + 1) ≤ a ^ (4 * p) :=
    Nat.pow_le_pow_right ha1 (by omega)
  omega

/-! ## Part 2: Universal Parametric Determinant Filtration over ANY `CommRing R` (Theorems 9–13) -/

/-- Standard monomial basis of `V_e ⊗ W_1` (`dim = 2(e+1)`):
    `s i` is the coefficient of `u^{e-i} v^i s` (`0 ≤ i ≤ e`),
    `w j` is the coefficient of `u^{e-j} v^j w` (`0 ≤ j ≤ e`). -/
structure StdSpace (R : Type) (e : Nat) where
  s : Fin (e + 1) → R
  w : Fin (e + 1) → R

/-- Lemma 4.1 filtration basis of `V_{e+1} ⊕ D · V_{e-1}` (`dim = (e+2) + e`):
    `q i` (`0 ≤ i ≤ e`) is quotient lift `u^{e-i} v^i s`, `q (e+1)` is `v^e w`,
    `k j` (`0 ≤ j < e`) is kernel vector `D u^{e-1-j} v^j = u^{e-j} v^j w - u^{e-1-j} v^{j+1} s`. -/
structure FiltSpace (R : Type) (e : Nat) where
  q : Fin (e + 2) → R
  k : Fin e → R

def stdZero (R : Type) [CommRing R] (e : Nat) : StdSpace R e :=
  ⟨fun _ => zero, fun _ => zero⟩

def stdAdd {R : Type} [CommRing R] {e : Nat} (x y : StdSpace R e) : StdSpace R e :=
  ⟨fun i => add (x.s i) (y.s i), fun j => add (x.w j) (y.w j)⟩

def stdSmul {R : Type} [CommRing R] {e : Nat} (c : R) (x : StdSpace R e) : StdSpace R e :=
  ⟨fun i => mul c (x.s i), fun j => mul c (x.w j)⟩

def filtZero (R : Type) [CommRing R] (e : Nat) : FiltSpace R e :=
  ⟨fun _ => zero, fun _ => zero⟩

def filtAdd {R : Type} [CommRing R] {e : Nat} (x y : FiltSpace R e) : FiltSpace R e :=
  ⟨fun i => add (x.q i) (y.q i), fun j => add (x.k j) (y.k j)⟩

def filtSmul {R : Type} [CommRing R] {e : Nat} (c : R) (x : FiltSpace R e) : FiltSpace R e :=
  ⟨fun i => mul c (x.q i), fun j => mul c (x.k j)⟩

/-- Forward unimodular basis transformation `B_e : FiltSpace R e → StdSpace R e`. -/
def filtToStd {R : Type} [CommRing R] (e : Nat) (v : FiltSpace R e) : StdSpace R e where
  s i := if h : i.val = 0 then v.q ⟨0, by omega⟩
         else sub (v.q ⟨i.val, by omega⟩) (v.k ⟨i.val - 1, by omega⟩)
  w j := if h : j.val < e then v.k ⟨j.val, h⟩
         else v.q ⟨e + 1, by omega⟩

/-- Exact closed-form inverse `B_e^{-1} : StdSpace R e → FiltSpace R e` over ANY `CommRing R`. -/
def stdToFilt {R : Type} [CommRing R] (e : Nat) (u : StdSpace R e) : FiltSpace R e where
  q i := if h0 : i.val = 0 then u.s ⟨0, by omega⟩
         else if h1 : i.val ≤ e then add (u.s ⟨i.val, by omega⟩) (u.w ⟨i.val - 1, by omega⟩)
         else u.w ⟨e, by omega⟩
  k j := u.w ⟨j.val, by omega⟩

private theorem mk2 {A B C : Type} (f : A → B → C) {a1 a2 : A} {b1 b2 : B}
    (ha : a1 = a2) (hb : b1 = b2) : f a1 b1 = f a2 b2 := by
  cases ha; cases hb; rfl

/-- Theorem 9 (Lem. 4.1, universal over any `CommRing R` and all `e ≥ 1`):
    `B_e` (`filtToStd`) and `B_e^{-1}` (`stdToFilt`) are exact two-sided `R`-module isomorphisms
    (unimodular over `ℤ`, requiring zero division). -/
theorem thm09_filtration_basis_isomorphism {R : Type} [CommRing R] (e : Nat) :
    (∀ v : FiltSpace R e, stdToFilt e (filtToStd e v) = v) ∧
    (∀ u : StdSpace R e, filtToStd e (stdToFilt e u) = u) ∧
    (∀ x y : FiltSpace R e, filtToStd e (filtAdd x y) = stdAdd (filtToStd e x) (filtToStd e y)) ∧
    (∀ c : R, ∀ x : FiltSpace R e, filtToStd e (filtSmul c x) = stdSmul c (filtToStd e x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    cases v with
    | mk q k =>
      apply mk2 FiltSpace.mk
      · funext ⟨i, hi⟩
        dsimp only [stdToFilt, filtToStd]
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i ≤ e
          · have hlt : i - 1 < e := by omega
            rw [dite_eq_right h0, dite_eq_left h1, dite_eq_right h0, dite_eq_left hlt]
            exact sub_add_cancel (q ⟨i, hi⟩) (k ⟨i - 1, hlt⟩)
          · have hlt : ¬ (e < e) := by omega
            rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right hlt]
            congr 1; exact Fin.ext (by dsimp only; omega)
      · funext ⟨j, hj⟩
        dsimp only [stdToFilt, filtToStd]
        rw [dite_eq_left hj]
  · intro u
    cases u with
    | mk s w =>
      apply mk2 StdSpace.mk
      · funext ⟨i, hi⟩
        dsimp only [filtToStd, stdToFilt]
        by_cases h0 : i = 0
        · subst h0; simp
        · have h1 : i ≤ e := by omega
          rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left h1]
          exact add_sub_cancel (s ⟨i, hi⟩) (w ⟨i - 1, by omega⟩)
      · funext ⟨j, hj⟩
        dsimp only [filtToStd, stdToFilt]
        by_cases hlt : j < e
        · rw [dite_eq_left hlt]
        · have h0 : ¬ (e + 1 = 0) := by omega
          have h1 : ¬ (e + 1 ≤ e) := by omega
          rw [dite_eq_right hlt, dite_eq_right h0, dite_eq_right h1]
          congr 1; exact Fin.ext (by dsimp only; omega)
  · intro x y
    apply mk2 StdSpace.mk
    · funext ⟨i, hi⟩
      dsimp only [filtToStd, filtAdd, stdAdd]
      by_cases h0 : i = 0
      · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left h0]
      · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h0]
        unfold sub
        have hneg : neg (add (x.k ⟨i - 1, by omega⟩) (y.k ⟨i - 1, by omega⟩)) =
                    add (neg (x.k ⟨i - 1, by omega⟩)) (neg (y.k ⟨i - 1, by omega⟩)) := by
          apply neg_eq_of_add_eq_zero
          rw [add_add_add_comm, add_right_neg, add_right_neg, add_zero]
        rw [hneg, add_add_add_comm]
    · funext ⟨j, hj⟩
      dsimp only [filtToStd, filtAdd, stdAdd]
      by_cases hlt : j < e
      · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
      · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt]
  · intro c x
    apply mk2 StdSpace.mk
    · funext ⟨i, hi⟩
      dsimp only [filtToStd, filtSmul, stdSmul]
      by_cases h0 : i = 0
      · rw [dite_eq_left h0, dite_eq_left h0]
      · rw [dite_eq_right h0, dite_eq_right h0, mul_sub]
    · funext ⟨j, hj⟩
      dsimp only [filtToStd, filtSmul, stdSmul]
      by_cases hlt : j < e
      · rw [dite_eq_left hlt, dite_eq_left hlt]
      · rw [dite_eq_right hlt, dite_eq_right hlt]

/-- Standard-basis slice multiplication `S_r : StdSpace R (b - 1) → StdSpace R (a + b - 2)`
    by monomial `f_r = u^{a - 1 - r} v^r` (`0 ≤ r < a`) for `C(a, b) ⊗ B_X(2)`. -/
def mulSliceStd {R : Type} [CommRing R] (a b r : Nat) (_ha : 1 ≤ a) (_hb : 2 ≤ b) (_hr : r < a)
    (u : StdSpace R (b - 1)) : StdSpace R (a + b - 2) where
  s i := if h : r ≤ i.val ∧ i.val - r < b then u.s ⟨i.val - r, by omega⟩ else zero
  w j := if h : r ≤ j.val ∧ j.val - r < b then u.w ⟨j.val - r, by omega⟩ else zero

/-- Conjugated Lemma 4.1 slice operator `M_r = B_{a+b-2}^{-1} ∘ S_r ∘ B_{b-1}`. -/
def conjSlice {R : Type} [CommRing R] (a b r : Nat) (ha : 1 ≤ a) (hb : 2 ≤ b) (hr : r < a)
    (v : FiltSpace R (b - 1)) : FiltSpace R (a + b - 2) :=
  stdToFilt (a + b - 2) (mulSliceStd a b r ha hb hr (filtToStd (b - 1) v))

/-- Polynomial-multiplication slice `C(a, m)` on degree-(m-1) vector `v : Fin m → R` at shift `r < a`. -/
def polyMulSlice {R : Type} [CommRing R] (a m r : Nat) (v : Fin m → R) : Fin (a + m - 1) → R :=
  fun i => if h : r ≤ i.val ∧ i.val - r < m then v ⟨i.val - r, h.2⟩ else zero

/-- Theorem 10 (Lem. 4.1, universal over any `CommRing R`, ALL `a ≥ 1, b ≥ 2, r < a`):
    The upper-right block of `M_r = B_{a+b-2}^{-1} S_r B_{b-1}` vanishes identically on EVERY
    kernel vector `(0, k)` — exact preservation of the determinant kernel filtration. -/
theorem thm10_lemma41_upper_right_vanishes {R : Type} [CommRing R]
    (a b r : Nat) (ha : 1 ≤ a) (hb : 2 ≤ b) (hr : r < a)
    (k : Fin (b - 1) → R) :
    (conjSlice a b r ha hb hr ⟨fun _ => zero, k⟩).q = (fun _ => zero) := by
  funext ⟨i, hi⟩
  dsimp only [conjSlice, stdToFilt, mulSliceStd, filtToStd]
  by_cases h0 : i = 0
  · subst h0
    rw [dite_eq_left rfl]
    by_cases hcond : r ≤ 0 ∧ 0 - r < b
    · rw [dite_eq_left hcond, dite_eq_left (Nat.zero_sub r)]
    · rw [dite_eq_right hcond]
  · by_cases h1 : i ≤ a + b - 2
    · rw [dite_eq_right h0, dite_eq_left h1]
      by_cases hleft : r < i ∧ i - r < b
      · have hs : r ≤ i ∧ i - r < b := ⟨by omega, hleft.2⟩
        have hw : r ≤ i - 1 ∧ (i - 1) - r < b := ⟨by omega, by omega⟩
        have hnz : ¬ (i - r = 0) := by omega
        have hlt : (i - 1) - r < b - 1 := by omega
        rw [dite_eq_left hs, dite_eq_right hnz, dite_eq_left hw, dite_eq_left hlt]
        unfold sub
        rw [zero_add]
        have hidx : (⟨i - r - 1, by omega⟩ : Fin (b - 1)) = ⟨(i - 1) - r, hlt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, add_left_neg]
      · by_cases hs : r ≤ i ∧ i - r < b
        · have hw : ¬ (r ≤ i - 1 ∧ (i - 1) - r < b) := by omega
          have hz : i - r = 0 := by omega
          rw [dite_eq_left hs, dite_eq_left hz, dite_eq_right hw, add_zero]
        · by_cases hw : r ≤ i - 1 ∧ (i - 1) - r < b
          · have hlt : ¬ ((i - 1) - r < b - 1) := by omega
            rw [dite_eq_right hs, dite_eq_left hw, dite_eq_right hlt, zero_add]
          · rw [dite_eq_right hs, dite_eq_right hw, add_zero]
    · rw [dite_eq_right h0, dite_eq_right h1]
      by_cases hw : r ≤ a + b - 2 ∧ (a + b - 2) - r < b
      · have hlt : ¬ ((a + b - 2) - r < b - 1) := by omega
        rw [dite_eq_left hw, dite_eq_right hlt]
      · rw [dite_eq_right hw]

/-- Theorem 11 (Lem. 4.1, universal over any `CommRing R`, ALL `a ≥ 1, b ≥ 2, r < a`):
    For EVERY vector `(q, k)`, the quotient output `(M_r (q, k)).q` equals the exact
    polynomial-multiplication tensor `C(a, b + 1)` acting on `q` at slice `r`. -/
theorem thm11_lemma41_quotient_block_exact {R : Type} [CommRing R]
    (a b r : Nat) (ha : 1 ≤ a) (hb : 2 ≤ b) (hr : r < a)
    (q : Fin (b - 1 + 2) → R) (k : Fin (b - 1) → R) :
    ∀ i : Fin (a + b - 2 + 2),
      (conjSlice a b r ha hb hr ⟨q, k⟩).q i =
      polyMulSlice a (b + 1) r (fun j => q ⟨j.val, by omega⟩) ⟨i.val, by omega⟩ := by
  intro ⟨i, hi⟩
  dsimp only [conjSlice, stdToFilt, mulSliceStd, filtToStd, polyMulSlice]
  by_cases h0 : i = 0
  · subst h0
    rw [dite_eq_left rfl]
    by_cases hr0 : r = 0
    · subst hr0
      have h1 : 0 ≤ 0 ∧ 0 - 0 < b := ⟨by omega, by omega⟩
      have h2 : 0 ≤ 0 ∧ 0 - 0 < b + 1 := ⟨by omega, by omega⟩
      rw [dite_eq_left h1, dite_eq_left rfl, dite_eq_left h2]
    · have h1 : ¬ (r ≤ 0 ∧ 0 - r < b) := by omega
      have h2 : ¬ (r ≤ 0 ∧ 0 - r < b + 1) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
  · by_cases h1 : i ≤ a + b - 2
    · rw [dite_eq_right h0, dite_eq_left h1]
      by_cases hltb : r ≤ i ∧ i - r < b
      · have hltb1 : r ≤ i ∧ i - r < b + 1 := ⟨hltb.1, by omega⟩
        rw [dite_eq_left hltb, dite_eq_left hltb1]
        by_cases hir0 : i - r = 0
        · have hw : ¬ (r ≤ i - 1 ∧ (i - 1) - r < b) := by omega
          rw [dite_eq_left hir0, dite_eq_right hw, add_zero]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have hw : r ≤ i - 1 ∧ (i - 1) - r < b := ⟨by omega, by omega⟩
          have hlt : (i - 1) - r < b - 1 := by omega
          rw [dite_eq_right hir0, dite_eq_left hw, dite_eq_left hlt]
          have hidx : (⟨i - r - 1, by omega⟩ : Fin (b - 1)) = ⟨(i - 1) - r, hlt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, sub_add_cancel]
      · by_cases heqb : r ≤ i ∧ i - r = b
        · have hltb1 : r ≤ i ∧ i - r < b + 1 := ⟨heqb.1, by omega⟩
          have hw : r ≤ i - 1 ∧ (i - 1) - r < b := ⟨by omega, by omega⟩
          have hlt : ¬ ((i - 1) - r < b - 1) := by omega
          rw [dite_eq_right hltb, dite_eq_left hw, dite_eq_right hlt, zero_add, dite_eq_left hltb1]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have hltb1 : ¬ (r ≤ i ∧ i - r < b + 1) := by omega
          have hw : ¬ (r ≤ i - 1 ∧ (i - 1) - r < b) := by omega
          rw [dite_eq_right hltb, dite_eq_right hw, add_zero, dite_eq_right hltb1]
    · rw [dite_eq_right h0, dite_eq_right h1]
      by_cases hrmax : r = a - 1
      · have hw : r ≤ a + b - 2 ∧ (a + b - 2) - r < b := ⟨by omega, by omega⟩
        have hlt : ¬ ((a + b - 2) - r < b - 1) := by omega
        have hltb1 : r ≤ i ∧ i - r < b + 1 := ⟨by omega, by omega⟩
        rw [dite_eq_left hw, dite_eq_right hlt, dite_eq_left hltb1]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · have hw : ¬ (r ≤ a + b - 2 ∧ (a + b - 2) - r < b) := by omega
        have hltb1 : ¬ (r ≤ i ∧ i - r < b + 1) := by omega
        rw [dite_eq_right hw, dite_eq_right hltb1]

/-- Theorem 12 (Lem. 4.1, universal over any `CommRing R`, ALL `a ≥ 1, b ≥ 2, r < a`):
    On EVERY kernel vector `(0, k)`, the kernel output `(M_r (0, k)).k` equals the exact
    polynomial-multiplication tensor `C(a, b - 1)` acting on `k` at slice `r`. -/
theorem thm12_lemma41_kernel_block_exact {R : Type} [CommRing R]
    (a b r : Nat) (ha : 1 ≤ a) (hb : 2 ≤ b) (hr : r < a)
    (k : Fin (b - 1) → R) :
    ∀ j : Fin (a + b - 2),
      (conjSlice a b r ha hb hr ⟨fun _ => zero, k⟩).k j =
      polyMulSlice a (b - 1) r k ⟨j.val, by omega⟩ := by
  intro ⟨j, hj⟩
  dsimp only [conjSlice, stdToFilt, mulSliceStd, filtToStd, polyMulSlice]
  by_cases hcond : r ≤ j ∧ j - r < b - 1
  · have hcondb : r ≤ j ∧ j - r < b := ⟨hcond.1, by omega⟩
    rw [dite_eq_left hcondb, dite_eq_left hcond.2, dite_eq_left hcond]
  · by_cases hcondb : r ≤ j ∧ j - r < b
    · have hnot : ¬ (j - r < b - 1) := by omega
      rw [dite_eq_left hcondb, dite_eq_right hnot, dite_eq_right hcond]
    · rw [dite_eq_right hcondb, dite_eq_right hcond]

/-- Cross-block nonzero predicate for Lemma 4.1 (`M_r` lower-left entry `(j, col)` at slice `r`). -/
def isCrossBlockEntry (a b r j col : Nat) : Bool :=
  decide (r < a - 1 ∧ j = r + b - 1 ∧ col = b)

def crossBlockTriples (a b : Nat) : List (Nat × Nat × Nat) :=
  (List.range a).flatMap fun r =>
    (List.range (a + b - 2)).flatMap fun j =>
      (List.range (b + 1)).filterMap fun col =>
        if isCrossBlockEntry a b r j col then some (r, j, col) else none

/-- Theorem 13 (Lem. 4.1, universal over any `CommRing R`, ALL `a ≥ 1, b ≥ 2`):
    (i) For every slice `r < a` and quotient input `(q, 0)`, the lower-left cross block satisfies
        `(M_r (q, 0)).k j = if j = r + b - 1 then q b else 0`;
    (ii) The exact total number of nonzero cross-block entries across all `r < a` is `a - 1`. -/
theorem thm13_lemma41_cross_block_exact_count {R : Type} [CommRing R]
    (a b : Nat) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    (∀ (r : Nat) (hr : r < a) (q : Fin (b - 1 + 2) → R) (j : Fin (a + b - 2)),
      (conjSlice a b r ha hb hr ⟨q, fun _ => zero⟩).k j =
      if j.val = r + b - 1 then q ⟨b - 1 + 1, by omega⟩ else zero) ∧
    (crossBlockTriples a b).length = a - 1 := by
  constructor
  · intro r hr q ⟨j, hj⟩
    dsimp only [conjSlice, stdToFilt, mulSliceStd, filtToStd]
    by_cases heq : j = r + b - 1
    · have hcond : r ≤ j ∧ j - r < b := ⟨by omega, by omega⟩
      have hnot : ¬ (j - r < b - 1) := by omega
      rw [dite_eq_left hcond, dite_eq_right hnot]
      simp only [heq, ite_true]
    · by_cases hcond : r ≤ j ∧ j - r < b
      · have hlt : j - r < b - 1 := by omega
        rw [dite_eq_left hcond, dite_eq_left hlt]
        simp only [heq, ite_false]
      · rw [dite_eq_right hcond]
        simp only [heq, ite_false]
  · -- Prove exact list cardinality = a - 1
    have hinner : ∀ r j : Nat,
        ((List.range (b + 1)).filterMap fun col =>
          if isCrossBlockEntry a b r j col then some (r, j, col) else none).length =
        if r < a - 1 ∧ j = r + b - 1 then 1 else 0 := by
      intro r j
      have hsplit : List.range (b + 1) = List.range b ++ [b] := List.range_succ
      rw [hsplit, List.filterMap_append, List.length_append]
      have hzero : ((List.range b).filterMap fun col =>
          if isCrossBlockEntry a b r j col then some (r, j, col) else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro col hmem
        have hlt : col < b := List.mem_range.mp hmem
        unfold isCrossBlockEntry
        simp [show ¬ (r < a - 1 ∧ j = r + b - 1 ∧ col = b) by omega]
      rw [hzero, List.length_nil, Nat.zero_add]
      unfold isCrossBlockEntry
      by_cases hc : r < a - 1 ∧ j = r + b - 1
      · simp [hc]
      · simp [hc]
    have hmid : ∀ r : Nat,
        ((List.range (a + b - 2)).flatMap fun j =>
          (List.range (b + 1)).filterMap fun col =>
            if isCrossBlockEntry a b r j col then some (r, j, col) else none).length =
        if r < a - 1 then 1 else 0 := by
      intro r
      rw [List.length_flatMap]
      have hmap : (List.map (fun j =>
          ((List.range (b + 1)).filterMap fun col =>
            if isCrossBlockEntry a b r j col then some (r, j, col) else none).length)
          (List.range (a + b - 2))) =
          List.map (fun j => if r < a - 1 ∧ j = r + b - 1 then 1 else 0) (List.range (a + b - 2)) := by
        apply List.map_congr_left
        intro j _
        exact hinner r j
      rw [hmap]
      have hsum : ∀ n : Nat,
          (List.map (fun j => if r < a - 1 ∧ j = r + b - 1 then 1 else 0) (List.range n)).sum =
          if r < a - 1 ∧ r + b - 1 < n then 1 else 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [List.range_succ, List.map_append, List.sum_append, ih]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            by_cases hlt : r < a - 1
            · by_cases heq : n = r + b - 1
              · subst heq; simp [hlt]
              · by_cases hlt2 : r + b - 1 < n
                · have hlt3 : r + b - 1 < n + 1 := by omega
                  simp [hlt, heq, hlt2, hlt3]
                · have hlt3 : ¬ (r + b - 1 < n + 1) := by omega
                  simp [hlt, heq, hlt2, hlt3]
            · simp [hlt]
      rw [hsum (a + b - 2)]
      by_cases hlt : r < a - 1
      · have hrb : r + b - 1 < a + b - 2 := by omega
        simp [hlt, hrb]
      · simp [hlt]
    unfold crossBlockTriples
    rw [List.length_flatMap]
    have hmap2 : (List.map (fun r =>
        ((List.range (a + b - 2)).flatMap fun j =>
          (List.range (b + 1)).filterMap fun col =>
            if isCrossBlockEntry a b r j col then some (r, j, col) else none).length)
        (List.range a)) =
        List.map (fun r => if r < a - 1 then 1 else 0) (List.range a) := by
      apply List.map_congr_left
      intro r _
      exact hmid r
    rw [hmap2]
    have hsum2 : ∀ n : Nat,
        (List.map (fun r => if r < a - 1 then 1 else 0) (List.range n)).sum =
        if n ≤ a - 1 then n else a - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          by_cases hlt : n < a - 1
          · have h1 : n ≤ a - 1 := by omega
            have h2 : n + 1 ≤ a - 1 := by omega
            simp only [hlt, h1, h2, ite_true]
          · by_cases hle : n ≤ a - 1
            · have h2 : ¬ (n + 1 ≤ a - 1) := by omega
              simp only [hlt, hle, h2, ite_true, ite_false]; omega
            · have h2 : ¬ (n + 1 ≤ a - 1) := by omega
              simp only [hlt, hle, h2, ite_false]; omega
    have hna : ¬ (a ≤ a - 1) := by omega
    rw [hsum2 a]
    simp only [hna, ite_false]

/-! ## Part 3: Universal Prop. 3.1 & Lemma 4.2 List-Level Bijections (Theorems 14–17) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Theorem 14 (Prop. 3.1, universal for ALL `M ≥ 1`):
    Exact congruence no-wrap equivalence `mod 5M` and exact squared-mismatch weight identity:
    for `1 ≤ g, h, u, v ≤ M`:
    (i) `(u - v + 2(g - h)) % (5M) = 0 ↔ u - v + 2(g - h) = 0`;
    (ii) when `u - v + 2(g - h) = 0`, `g^2 + (hu - h^2) + (-hv) = (g - h)^2 ≥ 0`
         and vanishes iff `g = h ∧ u = v`. -/
theorem thm14_prop31_fourier_nowrap_and_weight (M g h u v : Int)
    (hM : 1 ≤ M)
    (hg1 : 1 ≤ g) (hg2 : g ≤ M) (hh1 : 1 ≤ h) (hh2 : h ≤ M)
    (hu1 : 1 ≤ u) (hu2 : u ≤ M) (hv1 : 1 ≤ v) (hv2 : v ≤ M) :
    ((u - v + 2 * (g - h)) % (5 * M) = 0 ↔ u - v + 2 * (g - h) = 0) ∧
    (u - v + 2 * (g - h) = 0 →
      g * g + (h * u - h * h) + (-h * v) = (g - h) * (g - h) ∧
      0 ≤ (g - h) * (g - h) ∧
      ((g - h) * (g - h) = 0 ↔ g = h ∧ u = v)) := by
  constructor
  · constructor
    · intro hmod
      have hlo : -(5 * M) < u - v + 2 * (g - h) := by omega
      have hhi : u - v + 2 * (g - h) < 5 * M := by omega
      have hdiv := Int.mul_ediv_add_emod (u - v + 2 * (g - h)) (5 * M)
      rw [hmod, Int.add_zero] at hdiv
      let q := (u - v + 2 * (g - h)) / (5 * M)
      have hq : 5 * M * q = u - v + 2 * (g - h) := hdiv
      by_cases hq0 : q = 0
      · rw [hq0, Int.mul_zero] at hq; omega
      · by_cases hqp : 1 ≤ q
        · have hge : 5 * M * 1 ≤ 5 * M * q := by
            have h1 : 0 ≤ (5 * M) * (q - 1) := Int.mul_nonneg (by omega) (by omega)
            rw [Int.mul_sub] at h1; omega
          omega
        · have hle : 5 * M * q ≤ 5 * M * (-1) := by
            have h1 : 0 ≤ (5 * M) * ((-1) - q) := Int.mul_nonneg (by omega) (by omega)
            rw [Int.mul_sub] at h1; omega
          omega
    · intro hz; rw [hz]; exact Int.zero_emod (5 * M)
  · intro hz
    have hid : g * g + (h * u - h * h) + (-h * v) = (g - h) * (g - h) := by
      have e1 : (g - h) * (g - h) = g * g - 2 * (h * g) + h * h := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm g h]; omega
      have huv : u - v = -2 * (g - h) := by omega
      have e2 : h * u - h * v = -2 * (h * g) + 2 * (h * h) := by
        calc h * u - h * v = h * (u - v) := (Int.mul_sub h u v).symm
          _ = h * (-2 * (g - h)) := by rw [huv]
          _ = (-2) * (h * (g - h)) := by ac_rfl
          _ = (-2) * (h * g - h * h) := by rw [Int.mul_sub]
          _ = -2 * (h * g) + 2 * (h * h) := by rw [Int.mul_sub]; omega
      have e3 : -h * v = -(h * v) := Int.neg_mul h v
      omega
    refine ⟨hid, int_sq_nonneg (g - h), ?_⟩
    constructor
    · intro hsq
      have hgh : g - h = 0 := by
        by_cases h0 : g - h = 0
        · exact h0
        · by_cases hp : 0 < g - h
          · have : 0 < (g - h) * (g - h) := Int.mul_pos hp hp; omega
          · have hn : 0 < -(g - h) := by omega
            have : 0 < (-(g - h)) * (-(g - h)) := Int.mul_pos hn hn
            rw [Int.neg_mul_neg] at this; omega
      exact ⟨by omega, by omega⟩
    · rintro ⟨rfl, _⟩
      have h0 : g - g = 0 := by omega
      rw [h0]; omega

/-- All `M^4` tuples `(g, h, u, v) ∈ {1, ..., M}^4` (0-indexed shifted by `+1`). -/
def prop31WeightZeroList (M : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range M).flatMap fun (g : Nat) =>
    (List.range M).flatMap fun (h : Nat) =>
      (List.range M).flatMap fun (u : Nat) =>
        (List.range M).filterMap fun (v : Nat) =>
          if (Int.ofNat u) - (Int.ofNat v) + 2 * ((Int.ofNat g) - (Int.ofNat h)) = 0 ∧
             ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) = 0
          then some (g + 1, h + 1, u + 1, v + 1)
          else none

/-- Theorem 15 (Prop. 3.1, universal for ALL `M ≥ 1`):
    (i) Sharp `4x` degree bound: every Fourier survivor satisfies `(g - h)^2 ≤ ⌊(M - 1)/2⌋^2`;
    (ii) Exact attainability: for EVERY `M ≥ 1`, an explicit Fourier survivor in `[1..M]^4`
         attains `(g - h)^2 = ⌊(M - 1)/2⌋^2`;
    (iii) Exact list-level weight-0 cardinality: `(prop31WeightZeroList M).length = M * M`. -/
theorem thm15_prop31_exact_max_degree_and_w0_count (M : Nat) (hM : 1 ≤ M) :
    (∀ g h u v : Int, 1 ≤ g → g ≤ M → 1 ≤ h → h ≤ M → 1 ≤ u → u ≤ M → 1 ≤ v → v ≤ M →
      u - v + 2 * (g - h) = 0 →
      (g - h) * (g - h) ≤ (((M - 1) / 2 : Nat) : Int) * (((M - 1) / 2 : Nat) : Int)) ∧
    (∃ g h u v : Int, 1 ≤ g ∧ g ≤ M ∧ 1 ≤ h ∧ h ≤ M ∧ 1 ≤ u ∧ u ≤ M ∧ 1 ≤ v ∧ v ≤ M ∧
      u - v + 2 * (g - h) = 0 ∧
      (g - h) * (g - h) = (((M - 1) / 2 : Nat) : Int) * (((M - 1) / 2 : Nat) : Int)) ∧
    (prop31WeightZeroList M).length = M * M := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h u v hg1 hg2 hh1 hh2 hu1 hu2 hv1 hv2 hmod
    let k : Int := (((M - 1) / 2 : Nat) : Int)
    have hlo : -k ≤ g - h := by dsimp only [k]; omega
    have hhi : g - h ≤ k := by dsimp only [k]; omega
    have hp : 0 ≤ (k - (g - h)) * (k + (g - h)) := Int.mul_nonneg (by omega) (by omega)
    have hexp : (k - (g - h)) * (k + (g - h)) = k * k - (g - h) * (g - h) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (g - h) k]; omega
    dsimp only [k] at hp hexp
    omega
  · let k : Int := (((M - 1) / 2 : Nat) : Int)
    refine ⟨1 + k, 1, 1, 1 + 2 * k, by dsimp [k]; omega, by dsimp [k]; omega, by omega, by omega,
            by omega, by omega, by dsimp [k]; omega, by dsimp [k]; omega, by omega, ?_⟩
    have e1 : 1 + k - 1 = k := by omega
    rw [e1]
  · -- List length = M * M
    have hv : ∀ g h u : Nat,
        ((List.range M).filterMap fun (v : Nat) =>
          if (Int.ofNat u) - (Int.ofNat v) + 2 * ((Int.ofNat g) - (Int.ofNat h)) = 0 ∧
             ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) = 0
          then some (g + 1, h + 1, u + 1, v + 1) else none).length =
        if g = h ∧ u < M then 1 else 0 := by
      intro g h u
      have aux : ∀ n : Nat,
          ((List.range n).filterMap fun (v : Nat) =>
            if (Int.ofNat u) - (Int.ofNat v) + 2 * ((Int.ofNat g) - (Int.ofNat h)) = 0 ∧
               ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) = 0
            then some (g + 1, h + 1, u + 1, v + 1) else none).length =
          if g = h ∧ u < n then 1 else 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [List.range_succ, List.filterMap_append, List.length_append, ih]
            simp only [List.filterMap_cons, List.filterMap_nil]
            by_cases hcond : g = h ∧ u = n
            · rcases hcond with ⟨rfl, rfl⟩
              have hlt1 : ¬ (u < u) := by omega
              have hlt2 : u < u + 1 := by omega
              simp only [Int.sub_self, Int.mul_zero, Int.add_zero, and_self, ite_true,
                List.length_cons, List.length_nil, hlt1, hlt2, and_false, ite_false]
            · have hfalse : ¬ ((Int.ofNat u) - (Int.ofNat n) + 2 * ((Int.ofNat g) - (Int.ofNat h)) = 0 ∧
                               ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) = 0) := by
                rintro ⟨hz, hsq⟩
                have hgh : (Int.ofNat g) - (Int.ofNat h) = 0 := by
                  by_cases h0 : (Int.ofNat g) - (Int.ofNat h) = 0
                  · exact h0
                  · by_cases hp : 0 < (Int.ofNat g) - (Int.ofNat h)
                    · have : 0 < ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) := Int.mul_pos hp hp; omega
                    · have hn : 0 < -((Int.ofNat g) - (Int.ofNat h)) := by omega
                      have : 0 < (-((Int.ofNat g) - (Int.ofNat h))) * (-((Int.ofNat g) - (Int.ofNat h))) := Int.mul_pos hn hn
                      rw [Int.neg_mul_neg] at this; omega
                have hg_eq : g = h := Int.ofNat.inj (Int.sub_eq_zero.mp hgh)
                rw [hgh, Int.mul_zero, Int.add_zero] at hz
                have hu_eq : u = n := Int.ofNat.inj (Int.sub_eq_zero.mp hz)
                exact hcond ⟨hg_eq, hu_eq⟩
              simp only [hfalse, ite_false, List.length_nil, Nat.add_zero]
              by_cases hgh : g = h
              · by_cases hlt : u < n
                · have hlt2 : u < n + 1 := by omega
                  simp [hgh, hlt, hlt2]
                · have hlt2 : ¬ (u < n + 1) := by omega
                  simp [hgh, hlt, hlt2]
              · simp [hgh]
      exact aux M
    have hu : ∀ g h : Nat,
        ((List.range M).flatMap fun (u : Nat) =>
          (List.range M).filterMap fun (v : Nat) =>
            if (Int.ofNat u) - (Int.ofNat v) + 2 * ((Int.ofNat g) - (Int.ofNat h)) = 0 ∧
               ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) = 0
            then some (g + 1, h + 1, u + 1, v + 1) else none).length =
        if g = h then M else 0 := by
      intro g h
      rw [List.length_flatMap]
      have hmap : (List.map (fun (u : Nat) =>
          ((List.range M).filterMap fun (v : Nat) =>
            if (Int.ofNat u) - (Int.ofNat v) + 2 * ((Int.ofNat g) - (Int.ofNat h)) = 0 ∧
               ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) = 0
            then some (g + 1, h + 1, u + 1, v + 1) else none).length) (List.range M)) =
          List.map (fun _ => if g = h then 1 else 0) (List.range M) := by
        apply List.map_congr_left
        intro u hmem
        have hlt : u < M := List.mem_range.mp hmem
        rw [hv g h u]; simp [hlt]
      rw [hmap]
      have hsum_const : ∀ (c n : Nat), (List.map (fun _ => c) (List.range n)).sum = n * c := by
        intro c n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [List.range_succ, List.map_append, List.sum_append, ih]
            simp [Nat.succ_mul]
      rw [hsum_const]
      by_cases hgh : g = h <;> simp [hgh]
    have hh : ∀ g : Nat, g < M →
        ((List.range M).flatMap fun (h : Nat) =>
          (List.range M).flatMap fun (u : Nat) =>
            (List.range M).filterMap fun (v : Nat) =>
              if (Int.ofNat u) - (Int.ofNat v) + 2 * ((Int.ofNat g) - (Int.ofNat h)) = 0 ∧
                 ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) = 0
              then some (g + 1, h + 1, u + 1, v + 1) else none).length = M := by
      intro g hg
      rw [List.length_flatMap]
      have hmap : (List.map (fun (h : Nat) =>
          ((List.range M).flatMap fun (u : Nat) =>
            (List.range M).filterMap fun (v : Nat) =>
              if (Int.ofNat u) - (Int.ofNat v) + 2 * ((Int.ofNat g) - (Int.ofNat h)) = 0 ∧
                 ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) = 0
              then some (g + 1, h + 1, u + 1, v + 1) else none).length) (List.range M)) =
          List.map (fun h => if g = h then M else 0) (List.range M) := by
        apply List.map_congr_left
        intro h _; exact hu g h
      rw [hmap]
      have hsum : ∀ n : Nat,
          (List.map (fun h => if g = h then M else 0) (List.range n)).sum =
          if g < n then M else 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [List.range_succ, List.map_append, List.sum_append, ih]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            by_cases heq : g = n
            · subst heq; simp
            · by_cases hlt : g < n
              · have hlt2 : g < n + 1 := by omega
                simp [heq, hlt, hlt2]
              · have hlt2 : ¬ (g < n + 1) := by omega
                simp [heq, hlt, hlt2]
      rw [hsum M]; simp [hg]
    unfold prop31WeightZeroList
    rw [List.length_flatMap]
    have hmap : (List.map (fun (g : Nat) =>
        ((List.range M).flatMap fun (h : Nat) =>
          (List.range M).flatMap fun (u : Nat) =>
            (List.range M).filterMap fun (v : Nat) =>
              if (Int.ofNat u) - (Int.ofNat v) + 2 * ((Int.ofNat g) - (Int.ofNat h)) = 0 ∧
                 ((Int.ofNat g) - (Int.ofNat h)) * ((Int.ofNat g) - (Int.ofNat h)) = 0
              then some (g + 1, h + 1, u + 1, v + 1) else none).length) (List.range M)) =
        List.map (fun _ => M) (List.range M) := by
      apply List.map_congr_left
      intro g hmem
      exact hh g (List.mem_range.mp hmem)
    rw [hmap]
    have hsum_const : ∀ (c n : Nat), (List.map (fun _ => c) (List.range n)).sum = n * c := by
      intro c n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp [Nat.succ_mul]
    exact hsum_const M M

/-- Lemma 4.2 three-sector degeneration weights `w_Y(y)` and `w_Z(z)` on `C(a, 3h + a - 1)`. -/
def secWeightY (a h y : Nat) : Int :=
  if h ≤ y ∧ y ≤ 2 * h + a - 2 then 1 else 0

def secWeightZ (a h z : Nat) : Int :=
  if h + a - 1 ≤ z ∧ z ≤ 2 * h + a - 2 then -1 else 0

def secTotalWeight (a h x y : Nat) : Int :=
  secWeightY a h y + secWeightZ a h (x + y)

/-- Explicit three-sector embedding of `3 × ([a] × [h])` into `[a] × [3h + a - 1]`. -/
def sectorMap (a h : Nat) : Fin 3 → Nat → Nat → Nat × Nat
  | ⟨0, _⟩, u, r => (u, r)
  | ⟨1, _⟩, u, r => (a - 1 - u, h + u + r)
  | ⟨2, _⟩, u, r => (u, 2 * h + a - 1 + r)

/-- Explicit inverse decoding any weight-0 monomial `(x, y)` back to `(sector, u, r)`. -/
def sectorUnmap (a h x y : Nat) : Fin 3 × Nat × Nat :=
  if y < h then (⟨0, by omega⟩, x, y)
  else if y < 2 * h + a - 1 then (⟨1, by omega⟩, a - 1 - x, x + y - (h + a - 1))
  else (⟨2, by omega⟩, x, y - (2 * h + a - 1))

/-- Theorem 16 (Lem. 4.2, universal for ALL `a, h ≥ 1`):
    (i) Every monomial `(x, y) ∈ [a] × [3h + a - 1]` has `secTotalWeight a h x y ∈ {0, 1}`;
    (ii) `sectorMap` and `sectorUnmap` form an exact two-sided bijection between `Fin 3 × [a] × [h]`
         and the weight-0 monomials of `C(a, 3h + a - 1)` (preserving the `C(a, h)` sum law in
         all three branches, with first-leg reversal on the middle branch). -/
theorem thm16_lemma42_three_sector_weights_and_bijection (a h : Nat) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    (∀ x y : Nat, x < a → y < 3 * h + a - 1 →
      secTotalWeight a h x y = 0 ∨ secTotalWeight a h x y = 1) ∧
    (∀ (s : Fin 3) (u r : Nat), u < a → r < h →
      let (x, y) := sectorMap a h s u r
      x < a ∧ y < 3 * h + a - 1 ∧ secTotalWeight a h x y = 0 ∧
      sectorUnmap a h x y = (s, u, r)) ∧
    (∀ x y : Nat, x < a → y < 3 * h + a - 1 → secTotalWeight a h x y = 0 →
      let (s, u, r) := sectorUnmap a h x y
      u < a ∧ r < h ∧ sectorMap a h s u r = (x, y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    unfold secTotalWeight secWeightY secWeightZ
    by_cases hY : h ≤ y ∧ y ≤ 2 * h + a - 2
    · by_cases hZ : h + a - 1 ≤ x + y ∧ x + y ≤ 2 * h + a - 2
      · simp only [hY, hZ, and_self, ite_true]; left; rfl
      · simp only [hY, hZ, and_self, ite_true, ite_false]; right; rfl
    · have hZ : ¬ (h + a - 1 ≤ x + y ∧ x + y ≤ 2 * h + a - 2) := by omega
      simp only [hY, hZ, ite_false]; left; rfl
  · intro ⟨s, hs⟩ u r hu hr
    match s with
    | 0 =>
        dsimp only [sectorMap]
        refine ⟨hu, by omega, ?_, ?_⟩
        · unfold secTotalWeight secWeightY secWeightZ
          have hY : ¬ (h ≤ r ∧ r ≤ 2 * h + a - 2) := by omega
          have hZ : ¬ (h + a - 1 ≤ u + r ∧ u + r ≤ 2 * h + a - 2) := by omega
          simp only [hY, hZ, ite_false]; rfl
        · unfold sectorUnmap
          simp only [hr, ite_true]
    | 1 =>
        dsimp only [sectorMap]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · unfold secTotalWeight secWeightY secWeightZ
          have hY : h ≤ h + u + r ∧ h + u + r ≤ 2 * h + a - 2 := by omega
          have hZ : h + a - 1 ≤ (a - 1 - u) + (h + u + r) ∧ (a - 1 - u) + (h + u + r) ≤ 2 * h + a - 2 := by omega
          simp only [hY, hZ, and_self, ite_true]; rfl
        · unfold sectorUnmap
          have hlt1 : ¬ (h + u + r < h) := by omega
          have hlt2 : h + u + r < 2 * h + a - 1 := by omega
          simp only [hlt1, hlt2, ite_false, ite_true]
          exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    | 2 =>
        dsimp only [sectorMap]
        refine ⟨hu, by omega, ?_, ?_⟩
        · unfold secTotalWeight secWeightY secWeightZ
          have hY : ¬ (h ≤ 2 * h + a - 1 + r ∧ 2 * h + a - 1 + r ≤ 2 * h + a - 2) := by omega
          have hZ : ¬ (h + a - 1 ≤ u + (2 * h + a - 1 + r) ∧ u + (2 * h + a - 1 + r) ≤ 2 * h + a - 2) := by omega
          simp only [hY, hZ, ite_false]; rfl
        · unfold sectorUnmap
          have hlt1 : ¬ (2 * h + a - 1 + r < h) := by omega
          have hlt2 : ¬ (2 * h + a - 1 + r < 2 * h + a - 1) := by omega
          simp only [hlt1, hlt2, ite_false]
          exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    | s + 3 => omega
  · intro x y hx hy hw0
    unfold secTotalWeight secWeightY secWeightZ at hw0
    dsimp only [sectorUnmap]
    by_cases h1 : y < h
    · have hunmap : (if y < h then (⟨0, by omega⟩, x, y)
                     else if y < 2 * h + a - 1 then (⟨1, by omega⟩, a - 1 - x, x + y - (h + a - 1))
                     else (⟨2, by omega⟩, x, y - (2 * h + a - 1)) : Fin 3 × Nat × Nat) =
                     (⟨0, by omega⟩, x, y) := by simp only [h1, ite_true]
      rw [hunmap]
      exact ⟨hx, h1, rfl⟩
    · by_cases h2 : y < 2 * h + a - 1
      · have hY : h ≤ y ∧ y ≤ 2 * h + a - 2 := by omega
        have hZ : h + a - 1 ≤ x + y ∧ x + y ≤ 2 * h + a - 2 := by
          by_cases hz : h + a - 1 ≤ x + y ∧ x + y ≤ 2 * h + a - 2
          · exact hz
          · simp only [hY, hz, and_self, ite_true, ite_false] at hw0; omega
        have hunmap : (if y < h then (⟨0, by omega⟩, x, y)
                       else if y < 2 * h + a - 1 then (⟨1, by omega⟩, a - 1 - x, x + y - (h + a - 1))
                       else (⟨2, by omega⟩, x, y - (2 * h + a - 1)) : Fin 3 × Nat × Nat) =
                       (⟨1, by omega⟩, a - 1 - x, x + y - (h + a - 1)) := by simp only [h1, h2, ite_false, ite_true]
        rw [hunmap]
        dsimp only [sectorMap]
        exact ⟨by omega, by omega, Prod.ext (by omega) (by omega)⟩
      · have hunmap : (if y < h then (⟨0, by omega⟩, x, y)
                       else if y < 2 * h + a - 1 then (⟨1, by omega⟩, a - 1 - x, x + y - (h + a - 1))
                       else (⟨2, by omega⟩, x, y - (2 * h + a - 1)) : Fin 3 × Nat × Nat) =
                       (⟨2, by omega⟩, x, y - (2 * h + a - 1)) := by simp only [h1, h2, ite_false]
        rw [hunmap]
        dsimp only [sectorMap]
        exact ⟨hx, by omega, Prod.ext rfl (by omega)⟩

def lemma42Grid (a h : Nat) : List (Nat × Nat) :=
  (List.range a).flatMap fun x =>
    (List.range (3 * h + a - 1)).map fun y => (x, y)

private def cntPiece (lo hi n : Nat) : Nat :=
  if n ≤ lo then 0 else if n ≤ hi then n - lo else hi - lo

private theorem cntPiece_zero (lo hi : Nat) : cntPiece lo hi 0 = 0 := by
  unfold cntPiece; simp

private theorem cntPiece_step (lo hi n : Nat) (hlo : lo ≤ hi) :
    cntPiece lo hi (n + 1) = cntPiece lo hi n + if lo ≤ n ∧ n < hi then 1 else 0 := by
  unfold cntPiece
  by_cases h1 : n < lo
  · have h2 : n ≤ lo := by omega
    have h3 : n + 1 ≤ lo := by omega
    have h4 : ¬ (lo ≤ n ∧ n < hi) := by omega
    simp only [h2, h3, h4, ite_true, ite_false]
  · by_cases h2 : n < hi
    · have h3 : ¬ (n + 1 ≤ lo) := by omega
      have h4 : n + 1 ≤ hi := by omega
      have h5 : n ≤ hi := by omega
      have h6 : lo ≤ n ∧ n < hi := ⟨by omega, h2⟩
      by_cases heq : n = lo
      · have hle : n ≤ lo := by omega
        simp only [hle, h3, h4, h6, and_self, ite_true, ite_false]; omega
      · have h7 : ¬ (n ≤ lo) := by omega
        simp only [h3, h4, h5, h6, h7, and_self, ite_true, ite_false]; omega
    · have h3 : ¬ (n + 1 ≤ lo) := by omega
      have h4 : ¬ (n + 1 ≤ hi) := by omega
      have h5 : ¬ (lo ≤ n ∧ n < hi) := by omega
      by_cases heq : n = hi
      · have hle2 : n ≤ hi := by omega
        by_cases hle1 : n ≤ lo
        · simp only [hle1, h3, h4, h5, ite_true, ite_false]; omega
        · simp only [hle1, hle2, h3, h4, h5, ite_true, ite_false]; omega
      · have h6 : ¬ (n ≤ lo) := by omega
        have h7 : ¬ (n ≤ hi) := by omega
        simp only [h3, h4, h5, h6, h7, ite_false]; omega

private theorem cntPiece_full (lo hi n : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    cntPiece lo hi n = hi - lo := by
  unfold cntPiece
  by_cases h1 : n ≤ lo
  · have : hi = lo := by omega
    subst this; simp only [h1, ite_true]; omega
  · by_cases h2 : n ≤ hi
    · have : n = hi := by omega
      subst this; simp only [h1, h2, ite_false, ite_true]
    · simp only [h1, h2, ite_false]

/-- Theorem 17 (Lem. 4.2, universal for ALL `a, h ≥ 1`):
    Across the full `a(3h + a - 1)` monomial grid of `C(a, 3h + a - 1)`:
    (i) total grid size is `a * (3 * h + a - 1)`,
    (ii) exact weight-0 survivor count is `3 * a * h`,
    (iii) exact weight-+1 drop count is `a * (a - 1)`,
    (iv) exact negative-weight count is `0`. -/
theorem thm17_lemma42_exact_sector_and_drop_counts (a h : Nat) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    (lemma42Grid a h).length = a * (3 * h + a - 1) ∧
    ((lemma42Grid a h).filter fun p => decide (secTotalWeight a h p.1 p.2 = 0)).length = 3 * a * h ∧
    ((lemma42Grid a h).filter fun p => decide (secTotalWeight a h p.1 p.2 = 1)).length = a * (a - 1) ∧
    ((lemma42Grid a h).filter fun p => decide (secTotalWeight a h p.1 p.2 < 0)).length = 0 := by
  have hsum_const : ∀ (c n : Nat), (List.map (fun _ => c) (List.range n)).sum = n * c := by
    intro c n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp [Nat.succ_mul]
  have hrow_w0 : ∀ x : Nat, x < a →
      (((List.range (3 * h + a - 1)).map fun y => (x, y)).filter
        fun p => decide (secTotalWeight a h p.1 p.2 = 0)).length = 3 * h := by
    intro x hx
    have haux : ∀ n : Nat, n ≤ 3 * h + a - 1 →
        (((List.range n).map fun y => (x, y)).filter
          fun p => decide (secTotalWeight a h p.1 p.2 = 0)).length =
        cntPiece 0 h n +
        cntPiece (h + a - 1 - x) (2 * h + a - 1 - x) n +
        cntPiece (2 * h + a - 1) (3 * h + a - 1) n := by
      intro n hn
      induction n with
      | zero => simp [cntPiece_zero]
      | succ n ih =>
          rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih (by omega)]
          simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
          rw [cntPiece_step 0 h n (by omega),
              cntPiece_step (h + a - 1 - x) (2 * h + a - 1 - x) n (by omega),
              cntPiece_step (2 * h + a - 1) (3 * h + a - 1) n (by omega)]
          have hcond : secTotalWeight a h x n = 0 ↔
              ((0 ≤ n ∧ n < h) ∨
               (h + a - 1 - x ≤ n ∧ n < 2 * h + a - 1 - x) ∨
               (2 * h + a - 1 ≤ n ∧ n < 3 * h + a - 1)) := by
            unfold secTotalWeight secWeightY secWeightZ
            by_cases hY : h ≤ n ∧ n ≤ 2 * h + a - 2
            · by_cases hZ : h + a - 1 ≤ x + n ∧ x + n ≤ 2 * h + a - 2
              · simp only [hY, hZ, and_self, ite_true]; constructor <;> (intro _; omega)
              · simp only [hY, hZ, and_self, ite_true, ite_false]; constructor <;> (intro h0; omega)
            · have hZ : ¬ (h + a - 1 ≤ x + n ∧ x + n ≤ 2 * h + a - 2) := by omega
              simp only [hY, hZ, ite_false]; constructor <;> (intro _; omega)
          by_cases hI1 : 0 ≤ n ∧ n < h
          · have hI2 : ¬ (h + a - 1 - x ≤ n ∧ n < 2 * h + a - 1 - x) := by omega
            have hI3 : ¬ (2 * h + a - 1 ≤ n ∧ n < 3 * h + a - 1) := by omega
            have hw : secTotalWeight a h x n = 0 := hcond.mpr (Or.inl hI1)
            have hd : decide (secTotalWeight a h x n = 0) = true := decide_eq_true hw
            simp only [hd, hI1, hI2, hI3, and_self, ite_true, ite_false, List.length_cons, List.length_nil]
            omega
          · by_cases hI2 : h + a - 1 - x ≤ n ∧ n < 2 * h + a - 1 - x
            · have hI3 : ¬ (2 * h + a - 1 ≤ n ∧ n < 3 * h + a - 1) := by omega
              have hw : secTotalWeight a h x n = 0 := hcond.mpr (Or.inr (Or.inl hI2))
              have hd : decide (secTotalWeight a h x n = 0) = true := decide_eq_true hw
              simp only [hd, hI1, hI2, hI3, and_self, ite_true, ite_false, List.length_cons, List.length_nil]
              omega
            · by_cases hI3 : 2 * h + a - 1 ≤ n ∧ n < 3 * h + a - 1
              · have hw : secTotalWeight a h x n = 0 := hcond.mpr (Or.inr (Or.inr hI3))
                have hd : decide (secTotalWeight a h x n = 0) = true := decide_eq_true hw
                simp only [hd, hI1, hI2, hI3, and_self, ite_true, ite_false, List.length_cons, List.length_nil]
                omega
              · have hnw : ¬ (secTotalWeight a h x n = 0) := by
                  intro hw; rcases hcond.mp hw with h1 | h2 | h3
                  · exact hI1 h1
                  · exact hI2 h2
                  · exact hI3 h3
                have hd : decide (secTotalWeight a h x n = 0) = false := decide_eq_false hnw
                simp only [hd, Bool.false_eq_true, hI1, hI2, hI3, ite_false, List.length_nil]
                omega
    rw [haux (3 * h + a - 1) (Nat.le_refl _),
        cntPiece_full 0 h (3 * h + a - 1) (by omega) (by omega),
        cntPiece_full (h + a - 1 - x) (2 * h + a - 1 - x) (3 * h + a - 1) (by omega) (by omega),
        cntPiece_full (2 * h + a - 1) (3 * h + a - 1) (3 * h + a - 1) (by omega) (by omega)]
    omega
  have hrow_w1 : ∀ x : Nat, x < a →
      (((List.range (3 * h + a - 1)).map fun y => (x, y)).filter
        fun p => decide (secTotalWeight a h p.1 p.2 = 1)).length = a - 1 := by
    intro x hx
    have hpart : ∀ (L : List (Nat × Nat)),
        (∀ p ∈ L, secTotalWeight a h p.1 p.2 = 0 ∨ secTotalWeight a h p.1 p.2 = 1) →
        (L.filter fun p => decide (secTotalWeight a h p.1 p.2 = 0)).length +
        (L.filter fun p => decide (secTotalWeight a h p.1 p.2 = 1)).length = L.length := by
      intro L hL
      induction L with
      | nil => rfl
      | cons p ps ih =>
          have hp := hL p (by simp)
          have hps := ih (fun q hq => hL q (by simp [hq]))
          rcases hp with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega
    have hmem : ∀ p ∈ (List.range (3 * h + a - 1)).map (fun y => (x, y)),
        secTotalWeight a h p.1 p.2 = 0 ∨ secTotalWeight a h p.1 p.2 = 1 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨y, hy, rfl⟩
      exact (thm16_lemma42_three_sector_weights_and_bijection a h ha hh).1 x y hx (List.mem_range.mp hy)
    have hp := hpart _ hmem
    rw [hrow_w0 x hx, List.length_map, List.length_range] at hp
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lemma42Grid
    rw [List.length_flatMap]
    have hmap : List.map (fun x => ((List.range (3 * h + a - 1)).map fun y => (x, y)).length) (List.range a) =
                List.map (fun _ => 3 * h + a - 1) (List.range a) := by
      apply List.map_congr_left; intro x _; simp
    rw [hmap, hsum_const]
  · unfold lemma42Grid
    rw [List.filter_flatMap, List.length_flatMap]
    have hmap : List.map (fun x => (((List.range (3 * h + a - 1)).map fun y => (x, y)).filter
                  fun p => decide (secTotalWeight a h p.1 p.2 = 0)).length) (List.range a) =
                List.map (fun _ => 3 * h) (List.range a) := by
      apply List.map_congr_left; intro x hmem
      exact hrow_w0 x (List.mem_range.mp hmem)
    rw [hmap, hsum_const, Nat.mul_comm a (3 * h), Nat.mul_assoc 3 h a, Nat.mul_comm h a, ← Nat.mul_assoc]
  · unfold lemma42Grid
    rw [List.filter_flatMap, List.length_flatMap]
    have hmap : List.map (fun x => (((List.range (3 * h + a - 1)).map fun y => (x, y)).filter
                  fun p => decide (secTotalWeight a h p.1 p.2 = 1)).length) (List.range a) =
                List.map (fun _ => a - 1) (List.range a) := by
      apply List.map_congr_left; intro x hmem
      exact hrow_w1 x (List.mem_range.mp hmem)
    rw [hmap, hsum_const]
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp
    unfold lemma42Grid at hp
    rcases List.mem_flatMap.mp hp with ⟨x, hx, hp2⟩
    rcases List.mem_map.mp hp2 with ⟨y, hy, rfl⟩
    have h01 := (thm16_lemma42_three_sector_weights_and_bijection a h ha hh).1
      x y (List.mem_range.mp hx) (List.mem_range.mp hy)
    rcases h01 with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide

/-! ## Part 4: Non-Vacuity Witnesses (`ℤ` & `ℚ`) and Minimal Thresholds `a*(t)` (Theorems 18–20) -/

private theorem int_natCast_eq : ∀ n : Nat,
    (@CommRing.natCast Int ⟨0, 1, (· + ·), (- ·), (· * ·), Int.add_assoc, Int.add_comm,
      Int.zero_add, Int.add_left_neg, Int.mul_assoc, Int.mul_comm, Int.one_mul, Int.mul_add⟩ n) = (n : Int)
  | 0 => rfl
  | n + 1 => by
      show (@CommRing.natCast Int ⟨0, 1, (· + ·), (- ·), (· * ·), Int.add_assoc, Int.add_comm,
        Int.zero_add, Int.add_left_neg, Int.mul_assoc, Int.mul_comm, Int.one_mul, Int.mul_add⟩ n) + 1 = ((n + 1 : Nat) : Int)
      rw [int_natCast_eq n]; omega

instance instOrderedCommRingInt : OrderedCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le := (· ≤ ·)
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  zero_le_one := by omega
  not_one_le_zero := by omega
  add_le_add_left := fun c h => by omega
  mul_nonneg := Int.mul_nonneg
  cancel_nat_pos := fun k a b hk h => by
    rw [int_natCast_eq k] at h
    by_cases hab : a ≤ b
    · exact hab
    · have hpos : 0 < (k : Int) * (a - b) := Int.mul_pos (by omega) (by omega)
      rw [Int.mul_sub] at hpos; omega

/-- Theorem 18 (Non-Vacuity Witness #1 over `ℤ`):
    `Int` instantiates `OrderedCommRing`, and the product profile `P_prod(a, b) = a * b`
    satisfies ALL `SpectralProfile Int` axioms universally (proving non-vacuity). -/
def prodSpectralProfile : SpectralProfile Int where
  P a b := (a : Int) * (b : Int)
  nonneg a b ha hb := Int.mul_nonneg (by omega) (by omega)
  symm a b _ _ := Int.mul_comm (a : Int) (b : Int)
  base b _ := by
    rw [int_natCast_eq b]
    show (1 : Int) * (b : Int) = (b : Int)
    exact Int.one_mul (b : Int)
  concave a b ha hb := by
    show (a : Int) * ((b + 1 : Nat) : Int) + (a : Int) * ((b - 1 : Nat) : Int) ≤
         (a : Int) * (b : Int) + (a : Int) * (b : Int)
    have h1 : ((b + 1 : Nat) : Int) = (b : Int) + 1 := by omega
    have h2 : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
    rw [h1, h2, Int.mul_add, Int.mul_sub, Int.mul_one]
    omega
  triple a h ha hh := by
    rw [int_natCast_eq 3]
    show (3 : Int) * ((a : Int) * (h : Int)) ≤ (a : Int) * ((3 * h + a - 1 : Nat) : Int)
    have h1 : ((3 * h + a - 1 : Nat) : Int) = 3 * (h : Int) + ((a : Int) - 1) := by omega
    rw [h1, Int.mul_add]
    have hnn : 0 ≤ (a : Int) * ((a : Int) - 1) := Int.mul_nonneg (by omega) (by omega)
    have hc : (a : Int) * (3 * (h : Int)) = 3 * ((a : Int) * (h : Int)) := by ac_rfl
    omega

theorem thm18_nonvacuity_int_product_profile :
    ∀ a : Nat, 1 ≤ a →
      prodSpectralProfile.P a a = (a : Int) * (a : Int) ∧
      ((a ^ 4 : Nat) : Int) ≤ (prodSpectralProfile.P a a) * (prodSpectralProfile.P a a) * (prodSpectralProfile.P a a) := by
  intro a ha
  refine ⟨rfl, ?_⟩
  have h7 := thm07_main_lemma51_ordered_ring prodSpectralProfile a ha
  rw [int_natCast_eq (a ^ 4)] at h7
  show ((a ^ 4 : Nat) : Int) ≤ (prodSpectralProfile.P a a) * (prodSpectralProfile.P a a) * (prodSpectralProfile.P a a)
  change ((a ^ 4 : Nat) : Int) ≤ (1 * prodSpectralProfile.P a a) * prodSpectralProfile.P a a * prodSpectralProfile.P a a at h7
  rw [Int.one_mul] at h7
  exact h7

/-- Constructive exact rational representation `QRat` and its quotient `QField`. -/
structure QRat where
  num : Int
  den : Int
  hden : 0 < den

namespace QRat

def eqv (x y : QRat) : Prop := x.num * y.den = y.num * x.den

def zero : QRat := ⟨0, 1, by omega⟩
def one : QRat := ⟨1, 1, by omega⟩
def ofInt (n : Int) : QRat := ⟨n, 1, by omega⟩
def add (x y : QRat) : QRat := ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.hden y.hden⟩
def neg (x : QRat) : QRat := ⟨-x.num, x.den, x.hden⟩
def mul (x y : QRat) : QRat := ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.hden y.hden⟩
def le (x y : QRat) : Prop := x.num * y.den ≤ y.num * x.den

private theorem int_mul_le_right {a b d : Int} (hab : a ≤ b) (hd : 0 ≤ d) : a * d ≤ b * d := by
  have h := Int.mul_nonneg (by omega : 0 ≤ b - a) hd
  rw [Int.sub_mul] at h; omega

private theorem int_cancel_pos {a b d : Int} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hp := Int.mul_pos (by omega : 0 < a - b) hd
    rw [Int.sub_mul] at hp; omega

private theorem int_cancel_eq_pos {a b d : Int} (hd : 0 < d) (h : a * d = b * d) : a = b := by
  have h1 := int_cancel_pos hd (by omega : a * d ≤ b * d)
  have h2 := int_cancel_pos hd (by omega : b * d ≤ a * d)
  omega

theorem le_resp {x1 x2 y1 y2 : QRat} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    le x1 y1 = le x2 y2 := by
  apply propext
  unfold le eqv at *
  have hx1 : 0 ≤ x1.den := by have := x1.hden; omega
  have hx2 : 0 ≤ x2.den := by have := x2.hden; omega
  have hy1 : 0 ≤ y1.den := by have := y1.hden; omega
  have hy2 : 0 ≤ y2.den := by have := y2.hden; omega
  constructor <;> intro h
  · have h1 := int_mul_le_right h (Int.mul_nonneg hx2 hy2)
    have eL : x1.num * y1.den * (x2.den * y2.den) = (x1.num * x2.den) * (y1.den * y2.den) := by ac_rfl
    have eR : y1.num * x1.den * (x2.den * y2.den) = (y1.num * y2.den) * (x1.den * x2.den) := by ac_rfl
    rw [eL, eR, hx, hy] at h1
    have eL2 : x2.num * x1.den * (y1.den * y2.den) = (x2.num * y2.den) * (x1.den * y1.den) := by ac_rfl
    have eR2 : y2.num * y1.den * (x1.den * x2.den) = (y2.num * x2.den) * (x1.den * y1.den) := by ac_rfl
    rw [eL2, eR2] at h1
    exact int_cancel_pos (Int.mul_pos x1.hden y1.hden) h1
  · have h1 := int_mul_le_right h (Int.mul_nonneg hx1 hy1)
    have eL : x2.num * y2.den * (x1.den * y1.den) = (x2.num * x1.den) * (y2.den * y1.den) := by ac_rfl
    have eR : y2.num * x2.den * (x1.den * y1.den) = (y2.num * y1.den) * (x2.den * x1.den) := by ac_rfl
    rw [eL, eR, ← hx, ← hy] at h1
    have eL2 : x1.num * x2.den * (y2.den * y1.den) = (x1.num * y1.den) * (x2.den * y2.den) := by ac_rfl
    have eR2 : y1.num * y2.den * (x2.den * x1.den) = (y1.num * x1.den) * (x2.den * y2.den) := by ac_rfl
    rw [eL2, eR2] at h1
    exact int_cancel_pos (Int.mul_pos x2.hden y2.hden) h1

end QRat

def QField : Type := Quot QRat.eqv

namespace QField

def mk (x : QRat) : QField := Quot.mk QRat.eqv x

private def quotLift2 {β : Sort u} (f : QRat → QRat → β)
    (hr : ∀ a b1 b2, QRat.eqv b1 b2 → f a b1 = f a b2)
    (hl : ∀ a1 a2 b, QRat.eqv a1 a2 → f a1 b = f a2 b) : QField → QField → β :=
  fun x y =>
    Quot.lift (fun a => Quot.lift (fun b => f a b) (hr a) y)
      (fun a1 a2 ha => by
        induction y using Quot.ind with
        | _ b => exact hl a1 a2 b ha) x

def add : QField → QField → QField :=
  quotLift2 (fun x y => mk (QRat.add x y))
    (fun a b1 b2 hb => Quot.sound (by
      unfold QRat.eqv QRat.add at *; dsimp only
      rw [Int.add_mul, Int.add_mul]
      have c1 : a.num * b1.den * (a.den * b2.den) = a.num * b2.den * (a.den * b1.den) := by ac_rfl
      have c2 : b1.num * a.den * (a.den * b2.den) = (b1.num * b2.den) * (a.den * a.den) := by ac_rfl
      have c3 : b2.num * a.den * (a.den * b1.den) = (b2.num * b1.den) * (a.den * a.den) := by ac_rfl
      rw [c2, c3, hb]; omega))
    (fun a1 a2 b ha => Quot.sound (by
      unfold QRat.eqv QRat.add at *; dsimp only
      rw [Int.add_mul, Int.add_mul]
      have c1 : a1.num * b.den * (a2.den * b.den) = (a1.num * a2.den) * (b.den * b.den) := by ac_rfl
      have c2 : a2.num * b.den * (a1.den * b.den) = (a2.num * a1.den) * (b.den * b.den) := by ac_rfl
      have c3 : b.num * a1.den * (a2.den * b.den) = b.num * a2.den * (a1.den * b.den) := by ac_rfl
      rw [c1, c2, ha]; omega))

def neg : QField → QField :=
  Quot.lift (fun x => mk (QRat.neg x)) (fun a b h => Quot.sound (by
    unfold QRat.eqv QRat.neg at *; dsimp only
    rw [Int.neg_mul, Int.neg_mul, h]))

def mul : QField → QField → QField :=
  quotLift2 (fun x y => mk (QRat.mul x y))
    (fun a b1 b2 hb => Quot.sound (by
      unfold QRat.eqv QRat.mul at *; dsimp only
      have e1 : a.num * b1.num * (a.den * b2.den) = (b1.num * b2.den) * (a.num * a.den) := by ac_rfl
      have e2 : a.num * b2.num * (a.den * b1.den) = (b2.num * b1.den) * (a.num * a.den) := by ac_rfl
      rw [e1, e2, hb]))
    (fun a1 a2 b ha => Quot.sound (by
      unfold QRat.eqv QRat.mul at *; dsimp only
      have e1 : a1.num * b.num * (a2.den * b.den) = (a1.num * a2.den) * (b.num * b.den) := by ac_rfl
      have e2 : a2.num * b.num * (a1.den * b.den) = (a2.num * a1.den) * (b.num * b.den) := by ac_rfl
      rw [e1, e2, ha]))

def le : QField → QField → Prop :=
  quotLift2 QRat.le
    (fun _a _b1 _b2 hb => QRat.le_resp rfl hb)
    (fun _a1 _a2 _b ha => QRat.le_resp ha rfl)

theorem mk_add (x y : QRat) : add (mk x) (mk y) = mk (QRat.add x y) := rfl
theorem mk_neg (x : QRat) : neg (mk x) = mk (QRat.neg x) := rfl
theorem mk_mul (x y : QRat) : mul (mk x) (mk y) = mk (QRat.mul x y) := rfl
theorem mk_le (x y : QRat) : le (mk x) (mk y) = QRat.le x y := rfl

instance instCommRingQField : CommRing QField where
  zero := mk QRat.zero
  one := mk QRat.one
  add := add
  neg := neg
  mul := mul
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound
    unfold QRat.eqv QRat.add; dsimp only
    simp only [Int.add_mul]
    have e1 : x.num * y.den * z.den * (x.den * (y.den * z.den)) = x.num * (y.den * z.den) * (x.den * y.den * z.den) := by ac_rfl
    have e2 : y.num * x.den * z.den * (x.den * (y.den * z.den)) = y.num * z.den * x.den * (x.den * y.den * z.den) := by ac_rfl
    have e3 : z.num * (x.den * y.den) * (x.den * (y.den * z.den)) = z.num * y.den * x.den * (x.den * y.den * z.den) := by ac_rfl
    omega
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    unfold QRat.eqv QRat.add; dsimp only
    rw [Int.add_mul, Int.add_mul]
    have e1 : x.num * y.den * (y.den * x.den) = x.num * y.den * (x.den * y.den) := by ac_rfl
    have e2 : y.num * x.den * (y.den * x.den) = y.num * x.den * (x.den * y.den) := by ac_rfl
    omega
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    unfold QRat.eqv QRat.add QRat.zero; dsimp only
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg a := by
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    unfold QRat.eqv QRat.add QRat.neg QRat.zero; dsimp only
    rw [Int.neg_mul, Int.zero_mul, Int.mul_one]; omega
  mul_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound
    unfold QRat.eqv QRat.mul; dsimp only; ac_rfl
  mul_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    unfold QRat.eqv QRat.mul; dsimp only; ac_rfl
  one_mul a := by
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    unfold QRat.eqv QRat.mul QRat.one; dsimp only
    rw [Int.one_mul, Int.one_mul]
  left_distrib a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound
    unfold QRat.eqv QRat.mul QRat.add; dsimp only
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have e1 : x.num * (y.num * z.den) * (x.den * y.den * (x.den * z.den)) =
              x.num * y.num * (x.den * z.den) * (x.den * (y.den * z.den)) := by ac_rfl
    have e2 : x.num * (z.num * y.den) * (x.den * y.den * (x.den * z.den)) =
              x.num * z.num * (x.den * y.den) * (x.den * (y.den * z.den)) := by ac_rfl
    omega

theorem q_natCast_eq : ∀ n : Nat, (CommRing.natCast n : QField) = mk (QRat.ofInt n)
  | 0 => rfl
  | n + 1 => by
      change add (CommRing.natCast n : QField) (mk QRat.one) = mk (QRat.ofInt (n + 1 : Nat))
      rw [q_natCast_eq n]
      apply Quot.sound
      unfold QRat.eqv QRat.add QRat.ofInt QRat.one
      dsimp only; omega

instance instOrderedCommRingQField : OrderedCommRing QField where
  toCommRing := instCommRingQField
  le := le
  le_refl a := by
    induction a using Quot.ind with | _ x =>
    change QRat.le x x
    unfold QRat.le; omega
  le_trans {a b c} hxy hyz := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    change QRat.le x y at hxy
    change QRat.le y z at hyz
    change QRat.le x z
    unfold QRat.le at *
    have h1 := QRat.int_mul_le_right hxy (by have := z.hden; omega : 0 ≤ z.den)
    have h2 := QRat.int_mul_le_right hyz (by have := x.hden; omega : 0 ≤ x.den)
    have e1 : y.num * x.den * z.den = y.num * z.den * x.den := by ac_rfl
    have e2 : x.num * y.den * z.den = (x.num * z.den) * y.den := by ac_rfl
    have e3 : z.num * y.den * x.den = (z.num * x.den) * y.den := by ac_rfl
    exact QRat.int_cancel_pos y.hden (by omega)
  zero_le_one := by
    change QRat.le QRat.zero QRat.one
    unfold QRat.le QRat.zero QRat.one; dsimp only; omega
  not_one_le_zero := by
    change ¬ QRat.le QRat.one QRat.zero
    unfold QRat.le QRat.zero QRat.one; dsimp only; omega
  add_le_add_left {a b} c h := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    change QRat.le x y at h
    change QRat.le (QRat.add z x) (QRat.add z y)
    unfold QRat.le QRat.add at *; dsimp only
    rw [Int.add_mul, Int.add_mul]
    have h1 := QRat.int_mul_le_right h (Int.mul_nonneg (by have := z.hden; omega : 0 ≤ z.den) (by have := z.hden; omega : 0 ≤ z.den))
    have e1 : z.num * x.den * (z.den * y.den) = z.num * y.den * (z.den * x.den) := by ac_rfl
    have e2 : x.num * z.den * (z.den * y.den) = (x.num * y.den) * (z.den * z.den) := by ac_rfl
    have e3 : y.num * z.den * (z.den * x.den) = (y.num * x.den) * (z.den * z.den) := by ac_rfl
    omega
  mul_nonneg {a b} hx hy := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    change QRat.le QRat.zero x at hx
    change QRat.le QRat.zero y at hy
    change QRat.le QRat.zero (QRat.mul x y)
    unfold QRat.le QRat.mul QRat.zero at *; dsimp only at *
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢
    exact Int.mul_nonneg hx hy
  cancel_nat_pos k {a b} hk h := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    rw [q_natCast_eq k] at h
    change QRat.le (QRat.mul (QRat.ofInt k) x) (QRat.mul (QRat.ofInt k) y) at h
    change QRat.le x y
    unfold QRat.le QRat.mul QRat.ofInt at *; dsimp only at *
    rw [Int.one_mul, Int.one_mul] at h
    have e1 : (k : Int) * x.num * y.den = (x.num * y.den) * (k : Int) := by ac_rfl
    have e2 : (k : Int) * y.num * x.den = (y.num * x.den) * (k : Int) := by ac_rfl
    rw [e1, e2] at h
    exact QRat.int_cancel_pos (by omega : 0 < (k : Int)) h

/-- Exact zero-slack rational profile `P_{1/3}(a, b) = a + b - 1 + (1/3)(a - 1)(b - 1)`. -/
def tightRat (a b : Nat) : QRat :=
  ⟨3 * ((a : Int) + (b : Int) - 1) + ((a : Int) - 1) * ((b : Int) - 1), 3, by omega⟩

def tightSpectralProfile : SpectralProfile QField where
  P a b := mk (tightRat a b)
  nonneg a b ha hb := by
    change QRat.le QRat.zero (tightRat a b)
    unfold QRat.le QRat.zero tightRat; dsimp only
    have hprod : 0 ≤ ((a : Int) - 1) * ((b : Int) - 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  symm a b _ _ := Quot.sound (by
    unfold QRat.eqv tightRat; dsimp only
    rw [Int.mul_comm ((a : Int) - 1) ((b : Int) - 1)]; omega)
  base b hb := by
    rw [q_natCast_eq b]
    apply Quot.sound
    unfold QRat.eqv tightRat QRat.ofInt; dsimp only
    have h0 : ((1 : Nat) : Int) - 1 = 0 := by omega
    rw [h0, Int.zero_mul]; omega
  concave a b ha hb := by
    change QRat.le (QRat.add (tightRat a (b + 1)) (tightRat a (b - 1)))
                   (QRat.add (tightRat a b) (tightRat a b))
    unfold QRat.le QRat.add tightRat; dsimp only
    have hb1 : ((b + 1 : Nat) : Int) - 1 = (b : Int) := by omega
    have hb2 : ((b - 1 : Nat) : Int) - 1 = (b : Int) - 2 := by omega
    have hb3 : ((b + 1 : Nat) : Int) = (b : Int) + 1 := by omega
    have hb4 : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
    rw [hb1, hb2, hb3, hb4]
    have hsum : ((a : Int) - 1) * (b : Int) + ((a : Int) - 1) * ((b : Int) - 2) =
                2 * (((a : Int) - 1) * ((b : Int) - 1)) := by
      rw [← Int.mul_add]
      have h2 : (b : Int) + ((b : Int) - 2) = 2 * ((b : Int) - 1) := by omega
      rw [h2]; ac_rfl
    omega
  triple a h ha hh := by
    rw [q_natCast_eq 3]
    change QRat.le (QRat.mul (QRat.ofInt 3) (tightRat a h)) (tightRat a (3 * h + a - 1))
    unfold QRat.le QRat.mul QRat.ofInt tightRat; dsimp only
    have hB : ((3 * h + a - 1 : Nat) : Int) = 3 * (h : Int) + (a : Int) - 1 := by omega
    rw [hB]
    have hdiff : ((a : Int) - 1) * (3 * (h : Int) + (a : Int) - 1 - 1) -
                 3 * (((a : Int) - 1) * ((h : Int) - 1)) =
                 ((a : Int) - 1) * ((a : Int) + 1) := by
      have e1 : 3 * (((a : Int) - 1) * ((h : Int) - 1)) = ((a : Int) - 1) * (3 * ((h : Int) - 1)) := by ac_rfl
      rw [e1, ← Int.mul_sub]
      have e2 : 3 * (h : Int) + (a : Int) - 1 - 1 - 3 * ((h : Int) - 1) = (a : Int) + 1 := by omega
      rw [e2]
    have hnn : 0 ≤ ((a : Int) - 1) * ((a : Int) - 2) := by
      by_cases ha1 : a = 1
      · subst ha1; omega
      · exact Int.mul_nonneg (by omega) (by omega)
    have hgap : (3 * ((a : Int) + (3 * (h : Int) + (a : Int) - 1) - 1) +
                  ((a : Int) - 1) * (3 * (h : Int) + (a : Int) - 1 - 1)) -
                3 * (3 * ((a : Int) + (h : Int) - 1) + ((a : Int) - 1) * ((h : Int) - 1)) =
                ((a : Int) - 1) * ((a : Int) - 2) := by
      have e1 : ((a : Int) - 1) * ((a : Int) + 1) - 3 * ((a : Int) - 1) =
                ((a : Int) - 1) * ((a : Int) - 2) := by
        have e2 : 3 * ((a : Int) - 1) = ((a : Int) - 1) * 3 := Int.mul_comm _ _
        rw [e2, ← Int.mul_sub]
        have e3 : (a : Int) + 1 - 3 = (a : Int) - 2 := by omega
        rw [e3]
      omega
    omega

end QField

/-- Theorem 19 (Non-Vacuity Witness #2 over `ℚ` with Exact Zero-Slack Shifted Tripling):
    `QField` instantiates `OrderedCommRing`, `P_{1/3}(a, b) = a + b - 1 + (1/3)(a-1)(b-1)`
    satisfies ALL `SpectralProfile QField` axioms universally, AND achieves exact zero-slack
    shifted tripling `P_{1/3}(2, 3h + 1) = 3 · P_{1/3}(2, h)` for EVERY `h ≥ 1`. -/
theorem thm19_nonvacuity_qrat_tight_zero_slack :
    ∀ h : Nat, 1 ≤ h →
      QField.tightSpectralProfile.P 2 (3 * h + 1) =
      CommRing.mul (CommRing.natCast 3) (QField.tightSpectralProfile.P 2 h) := by
  intro h _hh
  rw [QField.q_natCast_eq 3]
  apply Quot.sound
  unfold QRat.eqv QRat.mul QRat.ofInt QField.tightRat
  dsimp only
  have h1 : ((3 * h + 1 : Nat) : Int) = 3 * (h : Int) + 1 := by omega
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  rw [h1, h2]
  omega

private theorem nat_one_plus_inv_pow (N : Nat) : ∀ m : Nat, m < N → (N + 1) ^ m * (N - m) ≤ N ^ (m + 1)
  | 0, _ => by simp
  | m + 1, hm => by
      have ih := nat_one_plus_inv_pow N m (by omega)
      have hlin : (N + 1) * (N - (m + 1)) ≤ N * (N - m) := by
        have e1 : (N + 1) * (N - (m + 1)) = N * (N - (m + 1)) + (N - (m + 1)) := by
          rw [Nat.add_mul, Nat.one_mul]
        have e2 : N * (N - m) = N * (N - (m + 1)) + N := by
          have hsub : N - m = (N - (m + 1)) + 1 := by omega
          rw [hsub, Nat.mul_add, Nat.mul_one]
        omega
      have hstep := Nat.mul_le_mul_left ((N + 1) ^ m) hlin
      have eL : (N + 1) ^ m * ((N + 1) * (N - (m + 1))) = (N + 1) ^ (m + 1) * (N - (m + 1)) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have eR : (N + 1) ^ m * (N * (N - m)) = N * ((N + 1) ^ m * (N - m)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm ((N + 1) ^ m) N, Nat.mul_assoc]
      rw [eL, eR] at hstep
      have hfin := Nat.mul_le_mul_left N ih
      rw [Nat.mul_comm N (N ^ (m + 1)), ← Nat.pow_succ] at hfin
      exact Nat.le_trans hstep hfin

private theorem nat_bernoulli (a : Nat) : ∀ d : Nat, 1 ≤ d → a ^ d + d * a ^ (d - 1) ≤ (a + 1) ^ d
  | 0, h => False.elim (by omega)
  | 1, _ => by simp
  | d + 2, _ => by
      have ih := nat_bernoulli a (d + 1) (by omega)
      have hmul := Nat.mul_le_mul_right (a + 1) ih
      have hmul' : (a ^ (d + 1) + (d + 1) * a ^ d) * (a + 1) ≤ (a + 1) ^ (d + 2) := by
        have hsub : d + 1 - 1 = d := by omega
        rw [hsub] at hmul
        rw [Nat.pow_succ]
        exact hmul
      have hsub2 : d + 2 - 1 = d + 1 := by omega
      rw [hsub2]
      have hexp : (a ^ (d + 1) + (d + 1) * a ^ d) * (a + 1) =
                  a ^ (d + 2) + (d + 2) * a ^ (d + 1) + (d + 1) * a ^ d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
        have e1 : a ^ (d + 1) * a = a ^ (d + 2) := (Nat.pow_succ a (d + 1)).symm
        have e2 : (d + 1) * a ^ d * a = (d + 1) * a ^ (d + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]
        have e3 : (d + 2) * a ^ (d + 1) = (d + 1) * a ^ (d + 1) + a ^ (d + 1) := Nat.succ_mul (d + 1) (a ^ (d + 1))
        rw [e1, e2, e3]; omega
      rw [hexp] at hmul'
      omega

private theorem supercritical_step_monotone (p q a : Nat) (hsuper : 3 * q < 4 * p)
    (ha : 1 ≤ a) (hN : 3 * q < 2 * a * a + a - 1)
    (hstep : 3 * q * (a + (4 * p - 3 * q)) ≤ (4 * p - 3 * q) * (2 * a * a + a - 1))
    (hcross : (2 * a - 1) ^ (3 * q) < a ^ (4 * p)) :
    (2 * (a + 1) - 1) ^ (3 * q) < (a + 1) ^ (4 * p) := by
  let m : Nat := 3 * q
  let d : Nat := 4 * p - 3 * q
  let N : Nat := 2 * a * a + a - 1
  have hd : 1 ≤ d := by omega
  have h4p : 4 * p = d + m := by omega
  have hN_eq : N = (a + 1) * (2 * a - 1) := by
    have e : (a + 1) * (2 * a - 1) = a * (2 * a - 1) + (2 * a - 1) := by rw [Nat.add_mul, Nat.one_mul]
    have e2 : a * (2 * a - 1) + a = 2 * a * a := by
      have : 2 * a - 1 + 1 = 2 * a := by omega
      calc a * (2 * a - 1) + a = a * (2 * a - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = a * (2 * a) := by rw [this]
      _ = 2 * a * a := by ac_rfl
    omega
  have hN1_eq : N + 1 = a * (2 * (a + 1) - 1) := by
    have e : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
    rw [e, Nat.mul_add, Nat.mul_one]
    have e2 : a * (2 * a) = 2 * a * a := by ac_rfl
    rw [e2]; omega
  -- Step 1: a^d * N ≤ (a + 1)^d * (N - m)
  have hbern := nat_bernoulli a d hd
  have hbern_a : a ^ d * (a + d) ≤ a * (a + 1) ^ d := by
    have hmul := Nat.mul_le_mul_left a hbern
    have eL : a * (a ^ d + d * a ^ (d - 1)) = a ^ d * (a + d) := by
      rw [Nat.mul_add, Nat.mul_add]
      have e1 : a * a ^ d = a ^ d * a := Nat.mul_comm _ _
      have e2 : a * (d * a ^ (d - 1)) = a ^ d * d := by
        have hpow : a * a ^ (d - 1) = a ^ d := by
          have : d = (d - 1) + 1 := by omega
          conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
        calc a * (d * a ^ (d - 1)) = d * (a * a ^ (d - 1)) := by ac_rfl
        _ = d * a ^ d := by rw [hpow]
        _ = a ^ d * d := Nat.mul_comm _ _
      rw [e1, e2]
    rw [eL] at hmul
    exact hmul
  have hstep' : m * (a + d) ≤ d * N := hstep
  have hlin : a * N ≤ (a + d) * (N - m) := by
    have e1 : (a + d) * (N - m) + (a + d) * m = (a + d) * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : m ≤ N)]
    have e2 : (a + d) * N = a * N + d * N := Nat.add_mul a d N
    have e3 : (a + d) * m = m * (a + d) := Nat.mul_comm _ _
    omega
  have h1 : a ^ d * N ≤ (a + 1) ^ d * (N - m) := by
    have h1a : a * (a ^ d * N) ≤ a * ((a + 1) ^ d * (N - m)) := by
      calc a * (a ^ d * N) = a ^ d * (a * N) := by ac_rfl
      _ ≤ a ^ d * ((a + d) * (N - m)) := Nat.mul_le_mul_left _ hlin
      _ = (a ^ d * (a + d)) * (N - m) := by ac_rfl
      _ ≤ (a * (a + 1) ^ d) * (N - m) := Nat.mul_le_mul_right _ hbern_a
      _ = a * ((a + 1) ^ d * (N - m)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h1a (by omega)
  -- Step 2: a^d * (N + 1)^m ≤ (a + 1)^d * N^m
  have hinv := nat_one_plus_inv_pow N m hN
  have h2 : a ^ d * (N + 1) ^ m ≤ (a + 1) ^ d * N ^ m := by
    have h2a : (N - m) * (a ^ d * (N + 1) ^ m) ≤ (N - m) * ((a + 1) ^ d * N ^ m) := by
      calc (N - m) * (a ^ d * (N + 1) ^ m) = a ^ d * ((N + 1) ^ m * (N - m)) := by ac_rfl
      _ ≤ a ^ d * N ^ (m + 1) := Nat.mul_le_mul_left _ hinv
      _ = (a ^ d * N) * N ^ m := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((a + 1) ^ d * (N - m)) * N ^ m := Nat.mul_le_mul_right _ h1
      _ = (N - m) * ((a + 1) ^ d * N ^ m) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2a (by omega)
  -- Step 3: rewrite in terms of (2a+1)^m and (2a-1)^m
  have hratio : a ^ (4 * p) * (2 * (a + 1) - 1) ^ m ≤ (a + 1) ^ (4 * p) * (2 * a - 1) ^ m := by
    rw [h4p, Nat.pow_add, Nat.pow_add]
    have eL : a ^ d * a ^ m * (2 * (a + 1) - 1) ^ m = a ^ d * (N + 1) ^ m := by
      rw [Nat.mul_assoc, ← Nat.mul_pow, ← hN1_eq]
    have eR : (a + 1) ^ d * (a + 1) ^ m * (2 * a - 1) ^ m = (a + 1) ^ d * N ^ m := by
      rw [Nat.mul_assoc, ← Nat.mul_pow, ← hN_eq]
    rw [eL, eR]
    exact h2
  have hpos_rhs : 0 < (2 * (a + 1) - 1) ^ m := Nat.pow_pos (by omega)
  have hlt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hcross hpos_rhs) hratio
  have hlt' : (2 * a - 1) ^ m * (2 * (a + 1) - 1) ^ m < (2 * a - 1) ^ m * (a + 1) ^ (4 * p) := by
    rw [Nat.mul_comm ((2 * a - 1) ^ m) ((a + 1) ^ (4 * p))]
    exact hlt
  exact Nat.lt_of_mul_lt_mul_left hlt'

private theorem quad_mono_up (m d a0 : Nat) (h1 : m < 2 * a0 * a0 + a0 - 1)
    (h2 : m * (a0 + d) ≤ d * (2 * a0 * a0 + a0 - 1)) (h3 : m ≤ 2 * d * a0) :
    ∀ k : Nat, a0 ≤ k → m < 2 * k * k + k - 1 ∧ m * (k + d) ≤ d * (2 * k * k + k - 1) := by
  intro k hk
  have aux : ∀ t : Nat,
      m < 2 * (a0 + t) * (a0 + t) + (a0 + t) - 1 ∧
      m * ((a0 + t) + d) ≤ d * (2 * (a0 + t) * (a0 + t) + (a0 + t) - 1) := by
    intro t
    induction t with
    | zero => simpa using And.intro h1 h2
    | succ t ih =>
        have hstep_N : 2 * (a0 + (t + 1)) * (a0 + (t + 1)) + (a0 + (t + 1)) - 1 =
                       (2 * (a0 + t) * (a0 + t) + (a0 + t) - 1) + (4 * (a0 + t) + 3) := by
          have e1 : 2 * (a0 + (t + 1)) * (a0 + (t + 1)) =
                    2 * (a0 + t) * (a0 + t) + 4 * (a0 + t) + 2 := by
            let s := a0 + t
            change 2 * (s + 1) * (s + 1) = 2 * s * s + 4 * s + 2
            rw [Nat.mul_add (2 * (s + 1)) s 1, Nat.mul_one,
                Nat.mul_add 2 s 1, Nat.mul_one, Nat.add_mul (2 * s) 2 s]
            omega
          have hposN : 1 ≤ 2 * (a0 + t) * (a0 + t) + (a0 + t) := by omega
          omega
        rw [hstep_N]
        refine ⟨by omega, ?_⟩
        rw [Nat.mul_add d]
        have eL : m * (a0 + (t + 1) + d) = m * (a0 + t + d) + m := by
          have : a0 + (t + 1) + d = (a0 + t + d) + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one]
        rw [eL]
        have hinc : m ≤ d * (4 * (a0 + t) + 3) := by
          have hle1 : 2 * d * a0 ≤ d * (4 * (a0 + t) + 3) := by
            have : 2 * d * a0 = d * (2 * a0) := by ac_rfl
            rw [this]
            exact Nat.mul_le_mul_left d (by omega)
          omega
        omega
  have heq : k = a0 + (k - a0) := by omega
  rw [heq]
  exact aux (k - a0)

private theorem global_minimality_cert (p q a0 a_star : Nat)
    (hsuper : 3 * q < 4 * p) (ha0 : 1 ≤ a0) (hle_star : a0 ≤ a_star)
    (hq1 : 3 * q < 2 * a0 * a0 + a0 - 1)
    (hq2 : 3 * q * (a0 + (4 * p - 3 * q)) ≤ (4 * p - 3 * q) * (2 * a0 * a0 + a0 - 1))
    (hq3 : 3 * q ≤ 2 * (4 * p - 3 * q) * a0)
    (hbase : ∀ k : Nat, 1 ≤ k → k < a0 → k ^ (4 * p) ≤ (2 * k - 1) ^ (3 * q))
    (hflip_lo : (a_star - 1) ^ (4 * p) ≤ (2 * (a_star - 1) - 1) ^ (3 * q))
    (hflip_hi : (2 * a_star - 1) ^ (3 * q) < a_star ^ (4 * p)) :
    ∀ k : Nat, 1 ≤ k → ((2 * k - 1) ^ (3 * q) < k ^ (4 * p) ↔ a_star ≤ k) := by
  have hmono_tail : ∀ n t : Nat, a0 ≤ n → (2 * n - 1) ^ (3 * q) < n ^ (4 * p) →
      (2 * (n + t) - 1) ^ (3 * q) < (n + t) ^ (4 * p) := by
    intro n t hn hcr
    induction t with
    | zero => simpa using hcr
    | succ t ih =>
        have hqm := quad_mono_up (3 * q) (4 * p - 3 * q) a0 hq1 hq2 hq3 (n + t) (by omega)
        have hst := supercritical_step_monotone p q (n + t) hsuper (by omega) hqm.1 hqm.2 ih
        have heq : n + (t + 1) = (n + t) + 1 := by omega
        rw [heq]
        exact hst
  intro k hk
  constructor
  · intro hlt
    match Nat.decLe a_star k with
    | isTrue hge => exact hge
    | isFalse hnot =>
        have hklt : k < a_star := by omega
        match Nat.decLt k a0 with
        | isTrue hsmall =>
            have hle := hbase k hk hsmall
            omega
        | isFalse hbig =>
            have hup := hmono_tail k (a_star - 1 - k) (by omega) hlt
            have heq : k + (a_star - 1 - k) = a_star - 1 := by omega
            rw [heq] at hup
            omega
  · intro hge
    have hup := hmono_tail a_star (k - a_star) hle_star hflip_hi
    have heq : a_star + (k - a_star) = k := by omega
    rw [heq] at hup
    exact hup

private theorem base_check_range (p q a0 : Nat)
    (hb : (List.range a0).all (fun k => decide (k = 0 ∨ k ^ (4 * p) ≤ (2 * k - 1) ^ (3 * q))) = true) :
    ∀ k : Nat, 1 ≤ k → k < a0 → k ^ (4 * p) ≤ (2 * k - 1) ^ (3 * q) := by
  intro k hk hlt
  have hmem : k ∈ List.range a0 := List.mem_range.mpr hlt
  have hd : decide (k = 0 ∨ k ^ (4 * p) ≤ (2 * k - 1) ^ (3 * q)) = true :=
    List.all_eq_true.mp hb k hmem
  rcases of_decide_eq_true hd with h0 | hle
  · omega
  · exact hle

/-- Theorem 20 (Universal Global Minimality of All Six Benchmark Refutation Thresholds `a*(t)` & Exponent Chain):
    Proves the FULL universal equivalence `∀ k ≥ 1, (2k - 1)^(3q) < k^(4p) ↔ a*(t) ≤ k`
    (certifying BOTH exact global minimality across ALL `1 ≤ k < a*(t)` AND persistence for ALL `k ≥ a*(t)`)
    for all six benchmark supercritical exponents `t = p/q ∈ {1, 9/10, 5/6, 9/11, 4/5, 7/9}`
    (`ω = 3t ∈ {3, 27/10, 5/2, 27/11, 12/5, 7/3}`, including `a*(7/9) = 134,217,715`),
    alongside the exact rational comparison chain `2 < 9/4 < 2.371177 < 5/2 < log_2(7) < 3`. -/
theorem thm20_minimal_refutation_thresholds_and_exponent_chain :
    -- t = 1 (ω = 3): exact global threshold a* = 7
    (∀ k : Nat, 1 ≤ k → ((2 * k - 1) ^ 3 < k ^ 4 ↔ 7 ≤ k)) ∧
    -- t = 9/10 (ω = 27/10): exact global threshold a* = 30
    (∀ k : Nat, 1 ≤ k → ((2 * k - 1) ^ 30 < k ^ 36 ↔ 30 ≤ k)) ∧
    -- t = 5/6 (ω = 5/2): exact global threshold a* = 508
    (∀ k : Nat, 1 ≤ k → ((2 * k - 1) ^ 18 < k ^ 20 ↔ 508 ≤ k)) ∧
    -- t = 9/11 (ω = 27/11): exact global threshold a* = 2043
    (∀ k : Nat, 1 ≤ k → ((2 * k - 1) ^ 33 < k ^ 36 ↔ 2043 ≤ k)) ∧
    -- t = 4/5 (ω = 12/5): exact global threshold a* = 32761
    (∀ k : Nat, 1 ≤ k → ((2 * k - 1) ^ 15 < k ^ 16 ↔ 32761 ≤ k)) ∧
    -- t = 7/9 (ω = 7/3): exact global threshold a* = 134,217,715
    (∀ k : Nat, 1 ≤ k → ((2 * k - 1) ^ 27 < k ^ 28 ↔ 134217715 ≤ k)) ∧
    -- Exact historical comparison chain: 2 < 9/4 < 2.371177 < 5/2 < log_2(7) < 3
    (2 * 4 < 9 ∧ 9 * 1000000 < 4 * 2371177 ∧ 2371177 * 2 < 5 * 1000000 ∧ 2 ^ 5 < 7 ^ 2 ∧ 7 < 2 ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  · exact global_minimality_cert 1 1 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (base_check_range 1 1 2 (by decide)) (by decide) (by decide)
  · exact global_minimality_cert 9 10 6 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (base_check_range 9 10 6 (by decide)) (by decide) (by decide)
  · exact global_minimality_cert 5 6 6 508 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (base_check_range 5 6 6 (by decide)) (by decide) (by decide)
  · exact global_minimality_cert 9 11 8 2043 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (base_check_range 9 11 8 (by decide)) (by decide) (by decide)
  · exact global_minimality_cert 4 5 9 32761 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (base_check_range 4 5 9 (by decide)) (by decide) (by decide)
  · exact global_minimality_cert 7 9 14 134217715 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (base_check_range 7 9 14 (by decide)) (by decide) (by decide)

end StrassenSpectralV2
