import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Linear automorphisms and dual Lie actions -/

noncomputable section

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]

/-- The linear automorphism giving the action of a group element in a representation. -/
abbrev representationLinearEquiv (ρ : Representation ℂ K M) (g : K) : M ≃ₗ[ℂ] M :=
  LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.toHomUnits g)

/-- The Lie action on the algebraic dual given by negative transpose. -/
def contragredientLie (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W) : L →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ W) where
  toFun x := -(σ x).dualMap
  map_add' x y := by
    ext f w
    simp [LinearMap.dualMap_apply, add_comm]
  map_smul' c x := by
    ext f w
    simp [LinearMap.dualMap_apply]
  map_lie' {x y} := by
    rw [LieHom.map_lie]
    ext f w
    simp [Ring.lie_def, LinearMap.dualMap_apply, Module.End.mul_apply, neg_sub]

end Langlands.Archimedean
