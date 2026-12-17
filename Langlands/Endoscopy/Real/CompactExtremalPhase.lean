import Langlands.Endoscopy.Real.CompactExtremalRestriction
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-! # Comparing the rank-one product with the compact reference-torus phase -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.CompactExtremal

open Finset

variable {n : ℕ}

/-- Common positive rank-one integral factor, with Euclidean area. -/
def integralFactor (d : ℤ) : ℂ := 2 * (Real.pi : ℂ) / d

/-- The pinned rank-one local coefficient for a positive gap, as an input formula. -/
def localFactor (d : ℤ) : ℂ := integralFactor d * Complex.I ^ d

/-- Product of the ratios on the extremal compact line. -/
def jacquetProduct (m : Weight n) : ℂ :=
  ∏ i, ∏ j ∈ Ioi i, integralFactor (m i - m j) / localFactor (m i - m j)

/-- Evaluation of the weight at the reference torus, given by the
    geometric exponents `n-1-2i`. -/
def torusPhase (m : Weight n) : ℂ :=
  (-Complex.I) ^ (∑ i, ((n : ℤ) - 1 - 2 * i.val) * m i)

lemma exponent_identity (m : Weight n) :
    (∑ i, ∑ j ∈ Ioi i, (m i - m j)) = ∑ i, ((n : ℤ) - 1 - 2 * i.val) * m i := by
  simp only [sum_sub_distrib]
  have he : (∑ i, ∑ j ∈ Ioi i, m j) = ∑ j, ∑ _i ∈ Iio j, m j := by
    simp_rw [show ∀ i : Fin n, Ioi i = univ.filter (i < ·) from fun i => by ext; simp,
      show ∀ j : Fin n, Iio j = univ.filter (· < j) from fun j => by ext; simp, sum_filter]
    rw [sum_comm]
  rw [he, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_const, Fin.card_Ioi, Fin.card_Iio, nsmul_eq_mul]
  rw [show ((n - 1 - i.val : ℕ) : ℤ) = n - 1 - (i.val : ℤ) by omega]
  ring

private lemma prod_powers {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (-Complex.I) ^ f i) = (-Complex.I) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero)]

lemma ratio {d : ℤ} (hd : 0 < d) :
    integralFactor d / localFactor d = (-Complex.I) ^ d := by
  have h : integralFactor d ≠ 0 := by
    unfold integralFactor
    exact div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      (by exact_mod_cast hd.ne')
  rw [localFactor, ← div_div, div_self h, one_div, ← inv_zpow, Complex.inv_I]

/-- Comparison by evaluating each ratio and counting the occurrences of
    each weight. Neither side of the comparison is a representation scalar. -/
theorem phase_identity {m : Weight n} (hm : StrictAnti m) : jacquetProduct m = torusPhase m := by
  unfold jacquetProduct torusPhase
  rw [← exponent_identity, ← prod_powers]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_powers]
  exact prod_congr rfl fun j hj => ratio (sub_pos.mpr (hm (mem_Ioi.mp hj)))

lemma torusPhase_ne_zero (m : Weight n) : torusPhase m ≠ 0 :=
  zpow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)

/-- Central character of the inducing powers at `J²`. -/
def centralValue (m : Weight n) : ℂ := (-1 : ℂ) ^ (((n : ℤ) - 1) * ∑ i, m i)

lemma phase_square (m : Weight n) : torusPhase m ^ 2 = centralValue m := by
  have h : (∑ i, ((n : ℤ) - 1 - 2 * i.val) * m i) =
      ((n : ℤ) - 1) * ∑ i, m i - 2 * ∑ i, (i.val : ℤ) * m i := by
    simp only [mul_sum, sub_mul, mul_assoc, sum_sub_distrib]
  unfold torusPhase centralValue
  rw [← zpow_natCast, ← zpow_mul, mul_comm _ ((2 : ℕ) : ℤ), zpow_mul,
    zpow_natCast, neg_sq, Complex.I_sq, h, zpow_sub₀ (by simp), zpow_mul _ 2,
    zpow_ofNat, neg_sq, one_pow, one_zpow, div_one]

/-- In a mixed pair the exponent is odd and the phase retains its sign. -/
theorem mixed_phase {m : Weight 2} (hm : StrictAnti m) (k : ℤ)
    (hk : m 0 - m 1 = 2*k + 1) :
    jacquetProduct m = (-1 : ℂ) ^ k * (-Complex.I) ∧ torusPhase m ^ 2 = -1 := by
  have he : torusPhase m = (-1 : ℂ) ^ k * (-Complex.I) := by
    have hp : (∑ i : Fin 2, ((2 : ℤ) - 1 - 2 * i.val) * m i) = 2*k + 1 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_one, Nat.cast_zero]
      rw [← hk]
      ring
    unfold torusPhase
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, hp, zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero),
      zpow_mul, zpow_one, zpow_ofNat, neg_sq, Complex.I_sq]
  rw [phase_identity hm, he, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm k,
    zpow_mul, zpow_natCast, neg_sq, one_pow, one_zpow, one_mul, neg_sq, Complex.I_sq]
  exact ⟨rfl, rfl⟩

/-- For two singleton blocks the uniform sufficient gap is 24. -/
theorem mixed_coefficient {m : Weight 2} (k : ℤ) (hk : m 0 - m 1 = 2*k + 1)
    (hl : 12 ≤ k) (a : Weight 2 → ℂ) (ha : Supported m a) (hr : a m = jacquetProduct m) :
    Separated m (clearingPower 2) ∧
    spectralCoeff (clearingPower 2) a (m + rho 2) = (-1 : ℂ) ^ k * (-Complex.I) ∧
    geometricCoeff (clearingPower 2) m (m + rho 2) = 1 ∧ torusPhase m ^ 2 = -1 := by
  have hg : gap 2 (clearingPower 2) = 24 := by decide
  have hm : Separated m (clearingPower 2) := by
    intro i j hij
    rw [hg]
    fin_cases i <;> fin_cases j <;> simp_all
    omega
  obtain ⟨hs, hc⟩ := coefficients hm a ha
  obtain ⟨hp, hsq⟩ := mixed_phase hm.strictAnti k hk
  exact ⟨hm, hs.trans (hr.trans hp), hc, hsq⟩

end Langlands.Endoscopy.Real.CompactExtremal
