import Langlands.Correspondence.Laumon.NearbyCycleCoefficientsCommon

/-!
# Nearby cycles on the strict charts commute with rationalization of coefficients

This module proves `NearbyCyclesRationalizationStatement`: the coefficient comparison of nearby
cycles is invertible along `𝒪_L ⟶ L` and along `L ⟶ ℚ̄_ℓ` for bounded below inputs.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] (L : PadicAlgCl.FiniteIntermediateField ℓ) {k : Type u} [Field k]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The coefficient comparison of nearby cycles along `𝒪_L ⟶ L` is invertible at bounded below
inputs. -/
theorem isIso_nearbyCyclesCoefficientMap_padicIntegersRingObjToContinuousMapRingObj
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) X))) (d : ℤ) [B.IsGE d] :
    IsIso (nearbyCyclesCoefficientMap (ι := ι) (padicIntegersRingObjToContinuousMapRingObj ℓ L)
      f B) := by
  apply isIso_nearbyCyclesCoefficientMap_of_isIso
  have := isGE_traitNearbyModel_input (ι := ι) f B d
  exact isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE ℓ L
    (traitNearbyModel ι f).j _ d

/-- The coefficient comparison of nearby cycles along `L ⟶ ℚ̄_ℓ` is invertible at bounded below
inputs. -/
theorem isIso_nearbyCyclesCoefficientMap_padicSubfieldRingObjToPadicAlgCl
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj L.1) X))) (d : ℤ) [B.IsGE d] :
    IsIso (nearbyCyclesCoefficientMap (ι := ι) (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L)
      f B) := by
  apply isIso_nearbyCyclesCoefficientMap_of_isIso
  have := isGE_traitNearbyModel_input (ι := ι) f B d
  exact isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE
    ℓ L (traitNearbyModel ι f).j _ d

/-- Nearby cycles on the strict charts commute with rationalization of `ℓ`-adic coefficients. -/
theorem nearbyCyclesRationalization : NearbyCyclesRationalizationStatement.{u} := by
  intro ℓ _ L k _ A _ ι X f
  exact ⟨fun B d _ ↦ isIso_nearbyCyclesCoefficientMap_padicIntegersRingObjToContinuousMapRingObj
      ℓ L f B d,
    fun B d _ ↦ isIso_nearbyCyclesCoefficientMap_padicSubfieldRingObjToPadicAlgCl ℓ L f B d⟩

end Langlands.Henniart.Laumon
