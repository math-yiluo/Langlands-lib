import Langlands.Global.SpecialUnitaryEulerVolume
import Langlands.GroupScheme.Examples.FiniteSpecialUnitaryCard
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # Normalized residue counts for special unitary groups -/

noncomputable section

open Matrix
open scoped BigOperators NNReal

set_option autoImplicit false

namespace Langlands.Global

universe u

open GroupScheme.FiniteHermitian GroupScheme.HermitianMatrix GroupScheme.SU3Root

/-- The point count over a residue field of size `q`, divided by `q` to the
dimension of the group. -/
def normalizedFiniteGroupOrder (G : Type*) (q d : ℕ) : ℝ≥0 :=
  (Nat.card G : ℝ≥0) / (q : ℝ≥0) ^ d

private def residueTerm (q : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  Real.toNNReal (1 - s ^ j * (q : ℝ) ^ (-(j : ℝ)))

private theorem pow_mul_residueTerm {q : ℕ} (hq : 1 < (q : ℝ)) {s : ℝ} (hs : |s| ≤ 1) (j : ℕ) :
    (q : ℝ) ^ j * residueTerm q s j = (q : ℝ) ^ j - s ^ j := by
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans hq
  have hj : 0 < (q : ℝ) ^ j := pow_pos hq₀ _
  have hsj : s ^ j ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs)
  have hnonneg : 0 ≤ 1 - s ^ j * ((q : ℝ) ^ j)⁻¹ := by
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hj]
    exact hsj.trans (one_le_pow₀ hq.le)
  rw [residueTerm, Real.rpow_neg hq₀.le, Real.rpow_natCast, Real.coe_toNNReal _ hnonneg,
    mul_sub, mul_one, mul_left_comm ((q : ℝ) ^ j), mul_inv_cancel₀ hj.ne', mul_one]

private theorem coe_eulerVolume_eq_finProduct (n q : ℕ) (s : ℝ) :
    (specialUnitaryEulerVolume (n + 1) q s : ℝ) =
      ∏ i : Fin n, residueTerm q s (i.val + 2) := by
  rw [specialUnitaryEulerVolume, NNReal.coe_prod,
    show Finset.Icc 2 (n + 1) = Finset.Ico 2 (n + 2) from
      (Finset.Ico_succ_right_eq_Icc 2 (n + 1)).symm,
    Finset.prod_Ico_eq_prod_range, show n + 2 - 2 = n by omega,
    ← Fin.prod_univ_eq_prod_range]
  simp only [residueTerm, Nat.add_comm 2]

private theorem sum_exponents (n : ℕ) :
    (∑ i : Fin n, ((i.val + 1) + (i.val + 2))) = (n + 1) ^ 2 - 1 := by
  have h : (∑ i : Fin n, ((i.val + 1) + (i.val + 2))) = n * (n + 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      ring
  rw [h, show (n + 1) ^ 2 = n * (n + 2) + 1 by ring, Nat.add_sub_cancel]

/-- For quadratic finite-field unitary groups the normalized order is the
special unitary Euler factor with sign `-1`. -/
theorem normalizedFiniteGroupOrder_specialUnitary
    {K L : Type u} [Field K] [Field L] [Algebra K L] [Finite K] [Finite L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    {n : ℕ} (H : Form (fieldInvolution K L) (Fin (n + 1))) :
    normalizedFiniteGroupOrder (specialUnitarySubgroup H) (Nat.card K) ((n + 1) ^ 2 - 1) =
      specialUnitaryEulerVolume (n + 1) (Nat.card K) (-1) := by
  let q := Nat.card K
  have hq : 1 < (q : ℝ) := by exact_mod_cast Finite.one_lt_card (α := K)
  apply NNReal.coe_injective
  simp only [normalizedFiniteGroupOrder, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow]
  rw [div_eq_iff (pow_ne_zero _ (zero_lt_one.trans hq).ne'), coe_eulerVolume_eq_finProduct,
    card_specialUnitarySubgroup H, Nat.cast_prod, ← sum_exponents n, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := congrArg (fun z : ℤ => (z : ℝ))
    (card_normOneVectors_succ K L (Algebra.IsQuadraticExtension.finrank_eq_two K L) (i.val + 1))
  push_cast at hi
  rw [hi, ← pow_mul_residueTerm hq (by norm_num : |(-1 : ℝ)| ≤ 1) (i.val + 2), pow_add]
  ring

/-- For split special unitary groups the residue group is special linear, and
its normalized order is the special unitary Euler factor with sign `1`. -/
theorem normalizedFiniteGroupOrder_specialLinear {K : Type*} [Field K] [Finite K] (n : ℕ) :
    normalizedFiniteGroupOrder (SpecialLinearGroup (Fin (n + 1)) K) (Nat.card K) ((n + 1) ^ 2 - 1) =
      specialUnitaryEulerVolume (n + 1) (Nat.card K) 1 := by
  let : Fintype K := Fintype.ofFinite K
  let q := Nat.card K
  let r : ℝ := q
  have hq : 1 < q := Finite.one_lt_card
  have hr : 1 < r := by
    change 1 < (q : ℝ)
    exact_mod_cast hq
  have hcount :
      (Nat.card (GL (Fin (n + 1)) K) : ℝ) =
        ∏ i : Fin (n + 1), (r ^ (n + 1) - r ^ i.rev.val) := by
    calc
      _ = ∏ i : Fin (n + 1), (r ^ (n + 1) - r ^ i.val) := by
        rw [card_GL_field, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro i _
        rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos i.isLt.le)]
        simp only [Nat.cast_pow, r, q, Nat.card_eq_fintype_card]
      _ = _ := Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp
  have hterm (i : Fin (n + 1)) :
      r ^ (n + 1) - r ^ i.rev.val = r ^ (n + 1) * residueTerm q 1 (i.val + 1) := by
    have hsum : i.rev.val + (i.val + 1) = n + 1 := by
      simp only [Fin.rev]
      have hi := i.isLt
      omega
    have hpow : r ^ i.rev.val * r ^ (i.val + 1) = r ^ (n + 1) := by rw [← pow_add, hsum]
    have hres : r ^ (i.val + 1) * residueTerm q 1 (i.val + 1) = r ^ (i.val + 1) - 1 := by
      simpa only [one_pow] using pow_mul_residueTerm hr (by norm_num : |(1 : ℝ)| ≤ 1) (i.val + 1)
    calc
      _ = r ^ i.rev.val * (r ^ (i.val + 1) - 1) := by rw [mul_sub, mul_one, hpow]
      _ = _ := by rw [← hres, ← mul_assoc, hpow]
  have hfirst : r * residueTerm q 1 1 = r - 1 := by
    simpa only [pow_one] using pow_mul_residueTerm hr (by norm_num : |(1 : ℝ)| ≤ 1) 1
  have hGL : (Nat.card (GL (Fin (n + 1)) K) : ℝ) =
      (specialUnitaryEulerVolume (n + 1) q 1 : ℝ) * r ^ ((n + 1) ^ 2 - 1) * (r - 1) := by
    calc
      _ = r ^ ((n + 1) ^ 2) * (residueTerm q 1 1 * (specialUnitaryEulerVolume (n + 1) q 1 : ℝ)) := by
        simp only [hcount, hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_mul, coe_eulerVolume_eq_finProduct, pow_two]
        rw [Fin.prod_univ_succ]
        rfl
      _ = _ := by
        have hd : (n + 1) ^ 2 = ((n + 1) ^ 2 - 1) + 1 :=
          (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.succ_pos _))).symm
        conv_lhs => rw [hd, pow_succ]
        rw [← hfirst]
        ring
  have hmul := congrArg (fun m : ℕ => (m : ℝ))
    (card_SL_mul_card_units (n := Fin (n + 1)) (R := K))
  rw [Nat.cast_mul, Nat.card_units, Nat.cast_sub hq.le, Nat.cast_one, hGL] at hmul
  apply NNReal.coe_injective
  simp only [normalizedFiniteGroupOrder, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow]
  apply (div_eq_iff (pow_ne_zero _ (zero_lt_one.trans hr).ne')).2
  exact mul_right_cancel₀ (sub_ne_zero.mpr hr.ne') hmul

end Langlands.Global
