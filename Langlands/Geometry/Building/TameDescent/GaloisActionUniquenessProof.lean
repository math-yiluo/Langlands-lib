import Langlands.Geometry.Building.TameDescent.GaloisAction
import Langlands.Geometry.Building.TameDescent.EquivariantRigidityProof

/-!
# Uniqueness of the Galois action on the building of a base change
-/

universe u

open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- Two semilinear Galois actions on the reduced building of a base change agree. -/
theorem galoisBuildingActionUniqueness :
    GaloisBuildingActionUniquenessStatement.{u} := by
  intro 𝔅 h𝔅 F _ _ _ _ l _ _ _ _ _ _ _ _hExt G _ hG ρ ρ' hρ hρ'
  apply MonoidHom.ext
  intro σ
  have hcomp :
      ValuationBuildingData.IsEquivariantBuildingIso
        (𝔅.baseChangeBuildingData F l G hG) (𝔅.baseChangeBuildingData F l G hG)
        (MonoidHom.id _) ((ρ σ⁻¹).trans (ρ' σ)) := by
    refine ⟨(hρ σ⁻¹).1.trans (hρ' σ).1, ?_⟩
    intro g y
    simp only [Equiv.trans_apply, (hρ σ⁻¹).2, (hρ' σ).2,
      ← rationalConjugate_mul, mul_inv_cancel, rationalConjugate_one, MonoidHom.id_apply]
  have hidentity :=
    equivariantBuildingAutomorphism 𝔅 h𝔅 l (baseChanged F l G)
      (isConnectedReductive_baseChanged F l G hG)
      ((ρ σ⁻¹).trans (ρ' σ)) hcomp
  apply Equiv.ext
  intro y
  have h := Equiv.congr_fun hidentity (ρ σ y)
  simpa only [Equiv.trans_apply, map_inv, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply, Equiv.refl_apply] using h.symm

end Langlands.Geometry.Building
