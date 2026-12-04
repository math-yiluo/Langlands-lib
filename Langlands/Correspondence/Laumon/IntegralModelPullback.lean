import Langlands.Correspondence.Laumon.CompactSupportIntegralRationalization
import Langlands.Correspondence.Laumon.FourierRealization
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsPull
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldModuleSheafComparison
import WeilConjectures.SixFunctors.ProEtale.Comparison.UpperStar
import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived

/-!
# Pullback of integral, rational, and residue cohomology models

Pulling back an integral model preserves its two scalar comparisons. The residue
comparison also commutes with the pullback from the étale to the pro-étale site.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)
  {X W : Scheme.{u}} (p : W ⟶ X)

/-- Pullback of bounded constructible complexes with coefficients in the integers of `E`. -/
def integralSchemeUpperStar :
    Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.1⟧ ⥤
      Dᵇc(W)⟦Profinite.padicIntegersRingObj ℓ E.1⟧ :=
  (boundedConstructible _).lift
    ((boundedConstructible _).ι ⋙
      (CondensedRing.upperStar (Profinite.padicIntegersRingObj ℓ E.1) p).leftDerivedFunctor)
    fun T ↦ boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ p T.obj T.property

variable (T : Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)

set_option maxHeartbeats 1500000 in
/-- Rationalization of the pulled-back integral model agrees with pullback after
rationalization. -/
def integralSchemeUpperStarRationalizationIso :
    (schemeUpperStar ℓ p).obj ((integralConstructibleToPadicAlgCl ℓ E X).obj T) ≅
      (integralConstructibleToPadicAlgCl ℓ E W).obj ((integralSchemeUpperStar ℓ E p).obj T) := by
  refine (boundedConstructible _).fullyFaithfulι.preimageIso ?_
  let H := (Mod.extendScalars (padicIntegersToPadicSubfield X ℓ E)).leftDerivedFunctor.obj T.obj
  have e₁ := (derivedUpperStarExtendScalarsIso
    (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) p).app H
  have e₂ := (derivedUpperStarExtendScalarsIso
    (padicIntegersRingObjToContinuousMapRingObj ℓ E) p).app T.obj
  exact e₁.symm ≪≫ (derivedExtendScalarsToPadicAlgCl W ℓ E).mapIso e₂.symm

set_option maxHeartbeats 1500000 in
/-- First derived residue reduction commutes with pulling back an integral model. -/
def integralSchemeUpperStarReductionIso :
    (derivedReduction W ℓ E.1).obj ((integralSchemeUpperStar ℓ E p).obj T).obj ≅
      (ProEtale.upperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)) p).mapDerivedCategory.obj
        ((derivedReduction X ℓ E.1).obj T.obj) := by
  let H := (Mod.extendScalars (padicIntegersToResidueField X ℓ E.1)).leftDerivedFunctor.obj T.obj
  let U := (residueFieldModuleSheaf W ℓ E.1).mapDerivedCategory
  have e₁ := (derivedUpperStarExtendScalarsIso
    (Profinite.padicIntegersRingObjToResidueField ℓ E.1) p).app T.obj
  have e₂ := (leftDerivedUpperStarIsoMapDerivedCategory
    (Profinite.continuousMapRingObj (integersResidueField ℓ E.1)) p).app H
  have e₃ := (Functor.mapDerivedCategorySquareIso
    (residueFieldModuleSheafUpperStarIso ℓ E.1 p)).app H
  exact U.mapIso e₁ ≪≫ U.mapIso e₂ ≪≫ e₃

variable (B : DerivedCategory.Plus (Sheaf X.smallEtaleTopology
  (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1))))

set_option maxHeartbeats 1600000 in
/-- The pullback of a bounded below étale model for the first residue reduction
is an étale model for the residue reduction of the pulled-back integral complex. -/
def integralSchemeUpperStarEtaleReductionIso
    (e : (derivedReduction X ℓ E.1).obj T.obj ≅
      D(ν^*(X)[ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)]).obj B.obj) :
    (derivedReduction W ℓ E.1).obj ((integralSchemeUpperStar ℓ E p).obj T).obj ≅
      D(ν^*(W)[ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)]).obj
        ((Functor.mapDerivedCategoryPlus
          (Etale.upperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)) p)).obj B).obj := by
  let A := ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)
  exact integralSchemeUpperStarReductionIso ℓ E p T ≪≫
    (ProEtale.upperStar A p).mapDerivedCategory.mapIso e ≪≫
    (Functor.mapDerivedCategorySquareIso (comparisonUpperStarUpperStarIso A p)).app B.obj

variable {Λ : Type (u + 1)} [CommRing Λ]

set_option maxHeartbeats 1600000 in
/-- If scalar extension of an étale residue model gives `G` in degree zero,
scalar extension of its pullback gives the pulled-back `G` in degree zero. -/
def etaleModelUpperStarExtendScalarsIso
    (ρ : ResidueFieldCoeff.{u} ℓ E.1 →+* Λ)
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (e : (Etale.sheafExtendScalars ρ X).leftDerivedFunctor.obj B.obj ≅
      (DerivedCategory.singleFunctor _ 0).obj G) :
    (Etale.sheafExtendScalars ρ W).leftDerivedFunctor.obj
      ((Functor.mapDerivedCategoryPlus
        (Etale.upperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)) p)).obj B).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj ((Etale.upperStar _ p).obj G) := by
  let A := ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)
  let C := ModuleCat.{u + 1} Λ
  let V := Etale.upperStar C p
  let ex := (Etale.sheafExtendScalars ρ W).leftDerivedFunctor
  exact ex.mapIso (((Etale.leftDerivedUpperStarIsoMapDerivedCategory A p).app B.obj).symm) ≪≫
    ((Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ p).app B.obj).symm ≪≫
    V.leftDerivedFunctor.mapIso e ≪≫
    (Etale.leftDerivedUpperStarIsoMapDerivedCategory C p).app _ ≪≫
    (V.mapDerivedCategorySingleFunctor 0).app G

end Langlands.Henniart.Laumon
