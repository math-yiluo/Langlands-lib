import Langlands.Correspondence.Laumon.NearbyCycleCoefficientsCommon

/-!
# Nearby cycles on the strict charts commute with reduction of coefficients

This module proves `NearbyCyclesReductionStatement`: the coefficient comparison of nearby cycles
is invertible along `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` for every input, and along `𝒪_E ⟶ 𝔽_E` for bounded below
inputs when `E` is finite over `ℚ_ℓ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- Nearby cycles on the strict charts commute with reduction of `ℓ`-adic coefficients. -/
theorem nearbyCyclesReduction : NearbyCyclesReductionStatement.{u} := by
  intro ℓ _ E _ _ k _ A _ ι X f
  refine ⟨fun n B ↦ ?_, fun B d hB ↦ ?_⟩
  · apply isIso_nearbyCyclesCoefficientMap_of_isIso
    have := isIso_derivedUpperStarExtendScalarsPushHom_integersModPow ℓ E n
      (traitNearbyModel ι f).j
    infer_instance
  · apply isIso_nearbyCyclesCoefficientMap_of_isIso
    have := isGE_traitNearbyModel_input (ι := ι) f B d
    exact isIso_derivedUpperStarExtendScalarsPushHom_residueField_app ℓ E
      (traitNearbyModel ι f).j _ d

end Langlands.Henniart.Laumon
