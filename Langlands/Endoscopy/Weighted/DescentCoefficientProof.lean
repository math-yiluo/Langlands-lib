import Langlands.Endoscopy.Weighted.DescentCoefficient
import Langlands.Endoscopy.Nonstandard.AnnihilatorIndexProof
import Langlands.Endoscopy.Nonstandard.CorootOrbitProof

/-! # The corrected passage from (20) to (21) in Waldspurger §6.3 -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard

/-- The dual index ratio is the inverse lattice index and hence the coefficient
multiplying the second stable value in the nonstandard comparison. -/
theorem descentCoefficient {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {Ω : Type*} [Fintype Ω] (m : SimpleCorootMatching M Ω)
    (X : Type*) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] :
    DescentCoefficientStatement m X := by
  intro S₁ S₂ D e he h₁ h₂ hD₁ hD₂ fD₁ fD₂
  have h₁₂ : M.S₁.relIndex M.S₂ = S₁.relIndex S₂ := by
    rw [← h₁, ← h₂, AddSubgroup.relIndex_map_map_of_injective _ _ he,
      AddSubgroup.relIndex_addSubgroupOf le_sup_right]
  have h₂₁ : M.S₂.relIndex M.S₁ = S₂.relIndex S₁ := by
    rw [← h₂, ← h₁, AddSubgroup.relIndex_map_map_of_injective _ _ he,
      AddSubgroup.relIndex_addSubgroupOf le_sup_left]
  have horbit := corootOrbit m
  have hcomm : S₁.Commensurable S₂ := by
    simpa only [AddSubgroup.Commensurable, AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
      h₁₂, h₂₁] using horbit.2.1.1
  have hinv : dualIndexRatio S₁ S₂ D = (relativeIndex S₁ S₂)⁻¹ := by
    obtain ⟨hprod, hdiv, hrev⟩ := annihilatorIndex X S₁ S₂ hcomm D hD₁ hD₂ fD₁ fD₂
    exact hprod.trans (hdiv.trans hrev)
  have hcoeff : dualIndexRatio S₁ S₂ D = ρ.coefficient M := by
    rw [hinv, ← horbit.2.2, relativeIndex, relativeIndex, h₁₂, h₂₁]
  refine ⟨hcomm, hinv, hcoeff, ?_⟩
  intro cI cJ hJ hIJ s₁ s₂
  rw [hcoeff, div_eq_iff hJ] at hIJ
  rw [hIJ, Complex.ofReal_mul, Complex.ofReal_ratCast, mul_comm _ (cJ : ℂ),
    mul_assoc, mul_right_inj' (Complex.ofReal_ne_zero.mpr hJ), eq_comm]

end Langlands.Endoscopy.Weighted
