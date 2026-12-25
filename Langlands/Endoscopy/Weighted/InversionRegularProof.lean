import Langlands.Endoscopy.Weighted.InversionRegular

/-! # Proof of the regular identity for inversion -/

namespace Langlands.Endoscopy.Weighted
open Inversion

universe u

/-- Both regular sums for the split torus with inversion equal one. -/
theorem inversionRegular : InversionRegularStatement.{u} := by
  classical
  intro F _ _ _ _ _ _ _ _ _ hp
  let _ := classFintype F hp
  intro D Δ
  have left : (summands F D Δ).endoscopic = 1 := by
    rw [RegularSummands.endoscopic, endoscopicRegularSum, Fintype.sum_unique]
    simp only [coefficient, Rat.cast_one, one_mul]
    exact stableUnit_eq
  suffices right : (summands F D Δ).transferred = 1 from ⟨left.trans right.symm, right⟩
  rw [RegularSummands.transferred, transferredRegularSum]
  let S : Set (Classes F) := (unitClass F).range
  have h (r : Classes F) :
      (summands F D Δ).factor r * (summands F D Δ).integral r /
        (((summands F D Δ).connected r).relIndex
          ((Inversion.twist F).centralizer ((summands F D Δ).δ r)) : ℂ) =
        (Δ.value r : ℂ) * supportedClass F r / 2 := by
    change (Δ.value r : ℂ) * orbital F (D.δ r) /
      ((⊥ : Subgroup Fˣ).relIndex ((Inversion.twist F).centralizer (D.δ r)) : ℂ) = _
    rw [orbital_eq F hp, component]
    norm_num
  simp_rw [h]
  refine (Finset.sum_congr_set S _ (fun _ => (1 / 2 : ℂ)) ?_ ?_).trans ?_
  · intro r hr
    rw [Δ.at_unit r hr, supportedClass, Set.indicator_of_mem hr, Units.val_one, one_mul]
  · intro r hr
    rw [supportedClass, Set.indicator_of_notMem hr, mul_zero, zero_div]
  · have hc : Fintype.card S = 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact card_support F hp
    rw [Finset.sum_const, Finset.card_univ, hc]
    norm_num

end Langlands.Endoscopy.Weighted
