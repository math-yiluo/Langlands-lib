import Langlands.Covering.KazhdanPatterson.KPComplexTorusJacobian
import Langlands.Representation.Archimedean.StandardModule

/-!
# Left covariance of the long intertwining integral over `ℂ`
-/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

open Langlands.Archimedean
open GeneralLinear (upperUnipotent UpperEntryPair permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open HarmonicAnalysis (AdditiveHaarMeasure)
open Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar)
open Global.RankinSelbergGlobal.ComplexJacquetChamberIntertwiner (entryHaar_isMulRightInvariant)

local instance covarianceNMeasurable (d : ℕ) : MeasurableSpace (upperUnipotent d ℂ) := borel _
local instance covarianceNBorel (d : ℕ) : BorelSpace (upperUnipotent d ℂ) := ⟨rfl⟩

variable {m : ℕ}

/-- `∏_{i<j} r_i / r_j = ∏_k r_k ^ (m - 2k)` over the positions `0, …, m`. -/
theorem prod_upperEntryPair_div (r : Fin (m + 1) → ℝ) (hr : ∀ k, r k ≠ 0) :
    ∏ ij : UpperEntryPair (m + 1), r ij.1.1 / r ij.1.2 = ∏ k, r k ^ ((m : ℤ) - 2 * (k : ℕ)) := by
  classical
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)
    (by simp) (fun p => r p.1 / r p.2)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  have hsplit : ∀ i j : Fin (m + 1), (if i < j then r i / r j else 1) =
      (if i < j then r i else 1) * (if i < j then (r j)⁻¹ else 1) := by
    intro i j
    split_ifs <;> simp [div_eq_mul_inv]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j : Fin (m + 1) => if i < j then (r j)⁻¹ else 1)]
  simp_rw [← Finset.prod_filter, Finset.prod_const]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 : (Finset.univ.filter fun j : Fin (m + 1) => k < j).card = m - k := by
    rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
    omega
  have h2 : (Finset.univ.filter fun i : Fin (m + 1) => i < k).card = k := by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [h1, h2, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (hr k)]
  congr 1
  have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
  push_cast [Nat.cast_sub hk]
  ring

theorem norm_entryScale_sq (a : Fin (m + 1) → ℂˣ) (ij : UpperEntryPair (m + 1)) :
    ‖(entryScale a ij : ℂ)‖ ^ 2 = ‖(a ij.1.2 : ℂ)‖ ^ 2 / ‖(a ij.1.1 : ℂ)‖ ^ 2 := by
  simp only [entryScale, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, mul_pow,
    inv_pow]
  ring

/-- The torus Jacobian of the long intertwining integral turns the character of the Weyl conjugate
into the normalized character of the reversed characters. -/
theorem principalSeriesCharacter_rev_mul (χ : ℕ → ℂˣ → ℂ) (a : Fin (m + 1) → ℂˣ) :
    principalSeriesCharacter ℂ (m + 1) χ (fun i => a (Fin.revPerm i)) *
        (((∏ ij : UpperEntryPair (m + 1), ‖(entryScale a ij : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) =
      principalSeriesCharacter ℂ (m + 1) (fun i => χ (m - i)) a := by
  set r : Fin (m + 1) → ℝ := fun k => ‖(a k : ℂ)‖ ^ 2 with hr_def
  have hr : ∀ k, r k ≠ 0 := fun k => pow_ne_zero _ (norm_ne_zero_iff.mpr (a k).ne_zero)
  have hr0 : ∀ k, (0 : ℝ) < r k := fun k => lt_of_le_of_ne (sq_nonneg _) (hr k).symm
  have hJ : (∏ ij : UpperEntryPair (m + 1), ‖(entryScale a ij : ℂ)‖ ^ 2)⁻¹ =
      ∏ k, r k ^ ((m : ℤ) - 2 * (k : ℕ)) := by
    rw [← prod_upperEntryPair_div r hr, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun ij _ => ?_
    rw [norm_entryScale_sq, inv_div]
  rw [hJ]
  unfold principalSeriesCharacter
  simp only [Complex.finrank_real_complex]
  rw [← Equiv.prod_comp Fin.revPerm (fun i => χ (i : ℕ) (a (Fin.revPerm i)) *
    ((‖(a (Fin.revPerm i) : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (((((m + 1 : ℕ) : ℂ)) - 1) / 2 - ((i : ℕ) : ℂ)))]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
  have hrev : ((Fin.revPerm (Fin.revPerm k) : Fin (m + 1)) : ℕ) = k := by simp
  have hrevk : ((Fin.revPerm k : Fin (m + 1)) : ℕ) = m - k := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [show ((Fin.rev k : Fin (m + 1)) : ℕ) = m - k by simp only [Fin.val_rev]; omega]
  have hrc : ((r k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr k)
  rw [mul_assoc]
  congr 1
  have hb : ((‖(a k : ℂ)‖ : ℂ) ^ 2) = ((r k : ℝ) : ℂ) := by simp [hr_def]
  rw [hb, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ hrc]
  congr 1
  push_cast [Nat.cast_sub hk]
  ring

/-- Left covariance of the long intertwining integral for the entry-product Haar measure: for
`f` in the principal series of `χ`, `I f (diag(a) v g) = χ'(a) I f(g)` where `χ'` is the
normalized character of the reversed characters `χ (m - i)`. -/
theorem longIntegral_diag_mul {χ : ℕ → ℂˣ → ℂ} {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hcov : ∀ (a : Fin (m + 1) → ℂˣ) (u : upperUnipotent (m + 1) ℂ)
      (x : Langlands.GeneralLinear (m + 1) ℂ),
      f (diagonalUnits a * u.val * x) = principalSeriesCharacter ℂ (m + 1) χ a * f x)
    (ν : AdditiveHaarMeasure ℂ) (a : Fin (m + 1) → ℂˣ) (v : upperUnipotent (m + 1) ℂ)
    (g : Langlands.GeneralLinear (m + 1) ℂ) :
    ∫ u : upperUnipotent (m + 1) ℂ, f ((permutation (m + 1) ℂ Fin.revPerm)⁻¹ * u.val *
        (diagonalUnits a * v.val * g)) ∂entryHaar ν (m + 1) =
      principalSeriesCharacter ℂ (m + 1) (fun i => χ (m - i)) a *
        ∫ u : upperUnipotent (m + 1) ℂ, f ((permutation (m + 1) ℂ Fin.revPerm)⁻¹ * u.val * g)
          ∂entryHaar ν (m + 1) := by
  set w := permutation (m + 1) ℂ Fin.revPerm
  have hD : w⁻¹ * (diagonalUnits a : Langlands.GeneralLinear (m + 1) ℂ) * w = diagonalUnits (fun i => a (Fin.revPerm i)) :=
    NormalizedIntertwining.Archimedean.PositiveIntertwining.permutation_inv_mul_diagonalUnits_mul
      Fin.revPerm a
  have h1 : ∀ u : upperUnipotent (m + 1) ℂ, f (w⁻¹ * u.val * (diagonalUnits a * v.val * g)) =
      principalSeriesCharacter ℂ (m + 1) χ (fun i => a (Fin.revPerm i)) *
        f (w⁻¹ * (conjDiag a u).val * (v.val * g)) := by
    intro u
    rw [conjDiag_val, ← hcov _ 1, ← hD]
    congr 1
    simp only [OneMemClass.coe_one, mul_one]
    group
  simp_rw [h1]
  rw [integral_const_mul, integral_conjDiag ν a (fun u : upperUnipotent (m + 1) ℂ =>
    f (w⁻¹ * u.val * (v.val * g)))]
  have : (entryHaar ν (m + 1)).IsMulRightInvariant := entryHaar_isMulRightInvariant ν m
  have hright : ∫ u : upperUnipotent (m + 1) ℂ, f (w⁻¹ * u.val * (v.val * g)) ∂entryHaar ν (m + 1) =
      ∫ u : upperUnipotent (m + 1) ℂ, f (w⁻¹ * u.val * g) ∂entryHaar ν (m + 1) := by
    have h := integral_mul_right_eq_self
      (μ := entryHaar ν (m + 1)) (fun u : upperUnipotent (m + 1) ℂ => f (w⁻¹ * u.val * g)) v
    simp only [Subgroup.coe_mul, mul_assoc] at h ⊢
    exact h
  rw [hright, Complex.real_smul, ← mul_assoc, mul_comm _ ((_ : ℝ) : ℂ),
    mul_comm ((_ : ℝ) : ℂ), principalSeriesCharacter_rev_mul]

end Langlands.KazhdanPatterson.ComplexExceptional
