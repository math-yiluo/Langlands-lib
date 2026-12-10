import Langlands.Geometry.LambdaAdicComparison
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategory
import WeilConjectures.CategoryTheory.ModuleObjects.ExtendChangeTransfer

/-!
# The ambient λ-adic realization is concentrated in degree zero

`ambientRealization P X` places the inverse limit `integralLimit P X` of a tower in degree
zero and applies the total left derived functor of extension of scalars along
`rationalizationMap P X`, from the integral coefficients `𝒪_E` of the presentation to the
rational coefficients `ℚ̄_ℓ`. This extension of scalars is exact
(`preservesFiniteLimits_extendScalars_rationalizationMap`). It is the composite of the
extensions along `𝒪_E ⟶ E` and `E ⟶ ℚ̄_ℓ`, which the Weil conjectures package proves exact
(`ProEtale.preservesFiniteLimits_extendScalars_padicIntegersToPadicSubfield` and
`ProEtale.CondensedRing.preservesFiniteLimits_extendScalars_padicSubfieldRingObjToPadicAlgCl`).
So the derived functor is computed termwise, and `ambientRealizationIsoSingle` identifies the
realization with the scalar extension of the integral limit placed in degree zero. This uses
no flatness or local freeness of the integral limit.

`isZero_gradedHom_of_subsingleton` is the criterion used for the graded pieces
`gradedHom ℓ k n` on the point: `Hom(𝟙⟦n⟧, K)` is trivial when `Hom(𝟙, K⟦-n⟧)` is.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

-- The same small-hom localization as in `LambdaAdicRealization`.
noncomputable local instance (priority := 30000) degreeZeroDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

/-- Extension of scalars along the integral-to-rational coefficient change is exact. -/
instance preservesFiniteLimits_extendScalars_rationalizationMap (X : Scheme.{u}) :
    PreservesFiniteLimits (Mod.extendScalars (rationalizationMap P X)) := by
  have : PreservesFiniteLimits (Mod.extendScalars
      (ProEtale.padicIntegersToPadicSubfield X ℓ P.stage)) :=
    ProEtale.preservesFiniteLimits_extendScalars_padicIntegersToPadicSubfield ℓ P.stage X
  have : PreservesFiniteLimits (Mod.extendScalars
      (ProEtale.padicSubfieldRingObjToPadicAlgCl X ℓ P.stage)) :=
    ProEtale.CondensedRing.preservesFiniteLimits_extendScalars_padicSubfieldRingObjToPadicAlgCl
      ℓ X P.stage
  have h : ProEtale.padicIntegersToPadicSubfield X ℓ P.stage ≫
      ProEtale.padicSubfieldRingObjToPadicAlgCl X ℓ P.stage = rationalizationMap P X :=
    (ProEtale.coefficientMap_comp _ _ X).symm
  exact preservesFiniteLimits_of_natIso (Mod.extendScalarsCompIsoOfEq h)

/-- The ambient realization of a tower is the scalar extension of its integral limit, placed in
degree zero. -/
noncomputable def ambientRealizationIsoSingle (X : Scheme.{u}) (M : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) :
    (ambientRealization P X).obj M ≅ (DerivedCategory.singleFunctor _ 0).obj
      ((Mod.extendScalars (rationalizationMap P X)).obj ((integralLimit P X).obj M)) :=
  (Mod.extendScalars (rationalizationMap P X)).leftDerivedFunctorIsoMapDerivedCategory.app _ ≪≫
    ((Mod.extendScalars (rationalizationMap P X)).mapDerivedCategorySingleFunctor 0).app _

/-- The shifted unit of the derived category of the point is the unit module placed in degree
zero and shifted. -/
noncomputable def shiftedUnitIso (k : Type u) [Field k] [Fact (ringChar k ≠ ℓ)] (n : ℤ) :
    shiftedUnit ℓ k n ≅
      (shiftFunctor _ n).obj ((DerivedCategory.singleFunctor _ 0).obj (𝟙_ (PointMod ℓ k))) :=
  Iso.refl _

/-- A graded piece `Hom(𝟙⟦n⟧, -)` vanishes on a complex `K` if `Hom(𝟙, K⟦-n⟧)` is trivial. -/
theorem isZero_gradedHom_of_subsingleton (k : Type u) [Field k] [Fact (ringChar k ≠ ℓ)] (n : ℤ)
    (K : DerivedCategory (PointMod ℓ k))
    (h : Subsingleton ((DerivedCategory.singleFunctor _ 0).obj (𝟙_ (PointMod ℓ k)) ⟶
      K⟦-n⟧)) :
    IsZero ((gradedHom ℓ k n).obj K) := by
  have : Subsingleton (shiftedUnit ℓ k n ⟶ K) :=
    @Equiv.subsingleton _ _ (((shiftedUnitIso k n).homCongr (Iso.refl K)).trans
      ((shiftEquiv (DerivedCategory (PointMod ℓ k)) n).toAdjunction.homEquiv _ _)) h
  have : Subsingleton ((gradedHom ℓ k n).obj K) := this
  exact ModuleCat.isZero_of_subsingleton _

end Langlands.Geometry.LambdaAdicRealization
