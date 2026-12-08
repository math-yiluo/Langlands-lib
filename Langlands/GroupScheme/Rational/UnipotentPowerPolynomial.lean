import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Binomial powers of unipotent matrices

The finite binomial sum interpolates all nonnegative integer powers of
a matrix whose difference from the identity is nilpotent. -/

noncomputable section

universe u v w z

open Polynomial Finset

set_option autoImplicit false

namespace Langlands.GroupScheme.UnipotentMatrix

variable (k : Type u) [Field k] [CharZero k]
variable {R : Type v} [CommRing R] [Algebra k R]

include k in
/-- Polynomial identities over a characteristic-zero field remain detectable
at nonnegative integers when the coefficients lie in any algebra over the field. -/
theorem polynomial_eq_zero_of_eval_natCast (p : R[X])
    (h : ∀ n : ℕ, p.eval (n : R) = 0) : p = 0 := by
  nontriviality R
  suffices ∀ d : ℕ, ∀ q : R[X], q.natDegree = d →
      (∃ start : ℕ, ∀ n ≥ start, q.eval (n : R) = 0) → q = 0 from
    this p.natDegree p rfl ⟨0, fun n _ => h n⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q hq hroot
    obtain ⟨start, hroot⟩ := hroot
    by_contra hq0
    obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (hroot start le_rfl)
    have hr0 : r ≠ 0 := by
      intro hz
      exact hq0 (by rw [hr, hz, mul_zero])
    have hdeg : d = 1 + r.natDegree := by
      rw [← hq, hr, (monic_X_sub_C _).natDegree_mul' hr0, natDegree_X_sub_C]
    apply hr0 (ih r.natDegree (by omega) r rfl ⟨start + 1, ?_⟩)
    intro n hn
    have hk : (n : k) - (start : k) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (show n ≠ start by omega))
    have hu : IsUnit ((n : R) - (start : R)) := by
      simpa only [map_sub, map_natCast] using (isUnit_iff_ne_zero.mpr hk).map (algebraMap k R)
    have he := hroot n (by omega : start ≤ n)
    rw [hr, eval_mul, eval_sub, eval_X, eval_C] at he
    exact hu.mul_right_injective (he.trans (mul_zero _).symm)

variable {I : Type w} [Fintype I] [DecidableEq I]

/-- The polynomial extending the coefficient `Nat.choose n j` in the exponent. -/
private def binomialCoefficient (j : ℕ) : k[X] :=
  C ((j.factorial : k)⁻¹) * descPochhammer k j

private theorem aeval_binomialCoefficient_natCast (n j : ℕ) :
    aeval (n : R) (binomialCoefficient k j) = (n.choose j : R) := by
  rw [← map_natCast (algebraMap k R) n, aeval_algebraMap_apply_eq_algebraMap_eval]
  rw [binomialCoefficient, eval_mul, eval_C, mul_comm, ← div_eq_mul_inv,
    ← Nat.cast_choose_eq_descPochhammer_div, map_natCast]

/-- The binomial sum through degree `d` for the matrix `1 + x`. -/
def binomialPower (d : ℕ) (x : Matrix I I R) (t : R) : Matrix I I R :=
  ∑ j ∈ range (d + 1), aeval t (binomialCoefficient k j) • x ^ j

omit [CharZero k] in
/-- Applying a coefficient algebra homomorphism commutes with the finite
binomial sum. -/
theorem map_binomialPower {S : Type z} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (d : ℕ) (x : Matrix I I R) (t : R) :
    f.mapMatrix (binomialPower k d x t) = binomialPower k d (f.mapMatrix x) (f t) := by
  simp only [binomialPower, map_sum]
  apply sum_congr rfl
  intro j _
  rw [← map_pow, aeval_algHom_apply]
  ext i l
  exact map_mul f _ _

private theorem sum_range_eq_of_zero {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    {a b : ℕ} (h : ∀ i ≥ a, f i = 0) (h' : ∀ i ≥ b, f i = 0) :
    ∑ i ∈ range a, f i = ∑ i ∈ range b, f i := by
  calc
    ∑ i ∈ range a, f i = ∑ i ∈ range (max a b), f i := by
      refine sum_subset (range_mono (le_max_left a b)) (fun i _ hi => ?_)
      exact h i (le_of_not_gt (fun hlt => hi (mem_range.mpr hlt)))
    _ = ∑ i ∈ range b, f i := by
      symm
      refine sum_subset (range_mono (le_max_right a b)) (fun i _ hi => ?_)
      exact h' i (le_of_not_gt (fun hlt => hi (mem_range.mpr hlt)))

/-- At a nonnegative integer the finite binomial sum is the ordinary power. -/
theorem binomialPower_natCast (d : ℕ) (x : Matrix I I R) (hx : x ^ (d + 1) = 0) (n : ℕ) :
    binomialPower k d x (n : R) = (1 + x) ^ n := by
  simp only [binomialPower, aeval_binomialCoefficient_natCast, Nat.cast_smul_eq_nsmul]
  rw [add_comm (1 : Matrix I I R) x, (Commute.one_right x).add_pow']
  simp_rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => n.choose j • (x ^ j * (1 : Matrix I I R) ^ l)), one_pow, mul_one]
  apply sum_range_eq_of_zero
  · intro j hj
    rw [pow_eq_zero_of_le hj hx, nsmul_zero]
  · intro j hj
    rw [Nat.choose_eq_zero_of_lt (by omega : n < j), zero_nsmul]

omit [CharZero k] in
/-- The binomial sum with polynomial parameter and constant matrix coefficients. -/
def binomialPowerPolynomial (d : ℕ) (x : Matrix I I R) (t : R[X]) : Matrix I I R[X] :=
  binomialPower k d ((Polynomial.CAlgHom (R := k)).mapMatrix x) t

omit [CharZero k] in
theorem eval_binomialPowerPolynomial (d : ℕ) (x : Matrix I I R) (t : R[X]) (r : R) :
    (Polynomial.evalRingHom r).mapMatrix (binomialPowerPolynomial k d x t) =
      binomialPower k d x (t.eval r) := by
  let e : R[X] →ₐ[k] R := (aeval r).restrictScalars k
  change e.mapMatrix (binomialPower k d ((Polynomial.CAlgHom (R := k)).mapMatrix x) t) =
    binomialPower k d x (e t)
  rw [map_binomialPower]
  congr 1
  ext i j
  exact eval_C

include k in
private theorem matrix_polynomial_ext_natCast (A B : Matrix I I R[X])
    (h : ∀ n : ℕ, (Polynomial.evalRingHom (n : R)).mapMatrix A =
      (Polynomial.evalRingHom (n : R)).mapMatrix B) : A = B := by
  apply Matrix.ext
  intro i j
  apply sub_eq_zero.mp
  apply polynomial_eq_zero_of_eval_natCast k
  intro n
  rw [eval_sub, sub_eq_zero]
  exact congrArg (fun M : Matrix I I R => M i j) (h n)

/-- Ordinary powers multiply the exponent of the binomial sum. -/
theorem binomialPower_pow (d : ℕ) (x : Matrix I I R) (hx : x ^ (d + 1) = 0)
    (r : R) (n : ℕ) :
    (binomialPower k d x r) ^ n = binomialPower k d x ((n : R) * r) := by
  have hp : (binomialPowerPolynomial k d x X) ^ n =
      binomialPowerPolynomial k d x ((n : R[X]) * X) := by
    apply matrix_polynomial_ext_natCast k
    intro m
    rw [map_pow, eval_binomialPowerPolynomial, eval_binomialPowerPolynomial,
      eval_mul, eval_natCast, eval_X, ← Nat.cast_mul,
      binomialPower_natCast k d x hx, binomialPower_natCast k d x hx, ← pow_mul,
      Nat.mul_comm m n]
  simpa only [map_pow, eval_binomialPowerPolynomial, eval_mul, eval_natCast, eval_X]
    using congrArg (Polynomial.evalRingHom r).mapMatrix hp

/-- The same exponent identity holds when the base matrix is raised to a natural power. -/
theorem binomialPower_pow_base (d : ℕ) (x : Matrix I I R) (hx : x ^ (d + 1) = 0)
    (r : R) (n : ℕ) (hy : ((1 + x) ^ n - 1) ^ (d + 1) = 0) :
    binomialPower k d ((1 + x) ^ n - 1) r = binomialPower k d x ((n : R) * r) := by
  have hp : binomialPowerPolynomial k d ((1 + x) ^ n - 1) X =
      binomialPowerPolynomial k d x ((n : R[X]) * X) := by
    apply matrix_polynomial_ext_natCast k
    intro m
    rw [eval_binomialPowerPolynomial, eval_binomialPowerPolynomial,
      eval_mul, eval_natCast, eval_X, ← Nat.cast_mul, binomialPower_natCast k d _ hy,
      binomialPower_natCast k d x hx, add_sub_cancel, ← pow_mul]
  simpa only [eval_binomialPowerPolynomial, eval_mul, eval_natCast, eval_X]
    using congrArg (Polynomial.evalRingHom r).mapMatrix hp

omit [CharZero k] in
/-- The finite binomial sum preserves the nilpotence bound on the difference
from the identity. -/
theorem binomialPower_sub_one_pow (d : ℕ) (x : Matrix I I R) (hx : x ^ (d + 1) = 0)
    (t : R) : (binomialPower k d x t - 1) ^ (d + 1) = 0 := by
  let coeff (j : ℕ) : R := aeval t (binomialCoefficient k j)
  let tail := ∑ j ∈ range d, coeff (j + 1) • x ^ j
  have hzero : coeff 0 = 1 := by simp [coeff, binomialCoefficient]
  have htail : binomialPower k d x t - 1 = x * tail := by
    change (∑ j ∈ range (d + 1), coeff j • x ^ j) - 1 = x * tail
    rw [sum_range_succ', hzero, pow_zero, one_smul, add_sub_cancel_right]
    change _ = x * ∑ j ∈ range d, coeff (j + 1) • x ^ j
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_succ', mul_smul_comm]
  have hcomm : Commute x tail :=
    Commute.sum_right _ _ _ (fun j _ => ((Commute.refl x).pow_right j).smul_right _)
  rw [htail, hcomm.mul_pow, hx, zero_mul]

omit [CharZero k] in
/-- The finite binomial sum of a unipotent matrix is a unit. -/
theorem isUnit_binomialPower (d : ℕ) (x : Matrix I I R) (hx : x ^ (d + 1) = 0) (t : R) :
    IsUnit (binomialPower k d x t) := by
  have h : IsNilpotent (binomialPower k d x t - 1) :=
    ⟨d + 1, binomialPower_sub_one_pow k d x hx t⟩
  simpa only [add_sub_cancel] using h.isUnit_one_add

/-- In characteristic zero the finite binomial polynomial at `1/n` inverts
the `n`th power on matrices satisfying a given unipotence bound. -/
def UnipotentMatrixPowerPolynomialStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (R : Type v) [CommRing R] [Algebra k R]
    (I : Type w) [Fintype I] [DecidableEq I] (d n : ℕ), 0 < n →
    ∀ x : Matrix I I R, (x - 1) ^ (d + 1) = 0 →
      (binomialPower k d (x - 1) (algebraMap k R ((n : k)⁻¹))) ^ n = x ∧
      binomialPower k d (x ^ n - 1) (algebraMap k R ((n : k)⁻¹)) = x

theorem unipotentMatrixPowerPolynomial : UnipotentMatrixPowerPolynomialStatement.{u, v, w} := by
  intro k _ _ R _ _ I _ _ d n hn x hx
  let r := algebraMap k R ((n : k)⁻¹)
  have hone : (n : R) * r = 1 := by
    change (n : R) * algebraMap k R ((n : k)⁻¹) = 1
    rw [← map_natCast (algebraMap k R) n, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one]
  have hroot : binomialPower k d (x - 1) 1 = x := by
    simpa only [Nat.cast_one, pow_one, add_sub_cancel]
      using binomialPower_natCast k d (x - 1) hx 1
  have hpow : binomialPower k d (x - 1) (n : R) = x ^ n := by
    simpa only [add_sub_cancel] using binomialPower_natCast k d (x - 1) hx n
  have hy : (x ^ n - 1) ^ (d + 1) = 0 := by
    rw [← hpow]
    exact binomialPower_sub_one_pow k d (x - 1) hx (n : R)
  constructor
  · rw [binomialPower_pow k d (x - 1) hx r n, hone, hroot]
  · have hy' : ((1 + (x - 1)) ^ n - 1) ^ (d + 1) = 0 := by simpa only [add_sub_cancel] using hy
    have h := binomialPower_pow_base k d (x - 1) hx r n hy'
    rw [add_sub_cancel, hone, hroot] at h
    exact h

end Langlands.GroupScheme.UnipotentMatrix
