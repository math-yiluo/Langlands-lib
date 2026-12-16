import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex
import Langlands.Endoscopy.Nonstandard.AnnihilatorQuotient

/-! # The reversed index of commensurable lattices in Waldspurger §6.3 -/

namespace Langlands.Endoscopy.Nonstandard

/-- For any common subgroup of finite index in both annihilators, the ratio in (20)
equals the relative index with the lattices in reverse order. -/
theorem annihilatorIndex (X : Type*) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] :
    AnnihilatorIndexStatement X := by
  intro S₁ S₂ h D hD₁ hD₂ _ fD₂
  have tower (S : AddSubgroup X) (hS : S₁ ⊓ S₂ ≤ S) (hf : (S₁ ⊓ S₂).IsFiniteRelIndex S)
      (hD : D ≤ latticeAnnihilator S) :
      D.relIndex (latticeAnnihilator S) * (S₁ ⊓ S₂).relIndex S =
        D.relIndex (latticeAnnihilator (S₁ ⊓ S₂)) := by
    obtain ⟨hle, _, _, hK, hQ⟩ := annihilatorQuotient X (S₁ ⊓ S₂) S hS hf
    rw [← hQ, ← hK]
    exact Subgroup.relIndex_mul_relIndex _ _ _ hD hle
  have h₁ := tower S₁ inf_le_left (.inf inferInstance h.2) hD₁
  have h₂ := tower S₂ inf_le_right (.inf h.1 inferInstance) hD₂
  rw [AddSubgroup.inf_relIndex_left] at h₁
  rw [AddSubgroup.inf_relIndex_right] at h₂
  dsimp only [annihilatorIndexFormula, relativeIndex]
  refine ⟨by rw [div_eq_mul_inv, mul_comm], ?_, by rw [inv_div]⟩
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr fD₂.relIndex_ne_zero)
    (Nat.cast_ne_zero.mpr h.2.relIndex_ne_zero)).mpr
  rw [mul_comm (S₁.relIndex S₂ : ℚ), ← Nat.cast_mul, ← Nat.cast_mul, h₁, h₂]

end Langlands.Endoscopy.Nonstandard
