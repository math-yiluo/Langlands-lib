import Langlands.AlgebraicGeometry.AdicCondensedScalarFunctions
import Langlands.Correspondence.Laumon.CompactSupportIntegralRationalization
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat
import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsComp
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeConstructible
import WeilConjectures.SixFunctors.Etale.Derived.RestrictScalars

/-!
# Degree-zero complexes of integral lattices

Local freeness makes scalar change of an integral lattice in degree zero agree
with ordinary scalar change. This applies both to rationalization and to residue
reduction, even though the residue map is not flat.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open Langlands.AlgebraicGeometry
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ) {X : Scheme.{u}}
  {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)}
  (hM : IsLocallyFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X) M)

/-- The degree-zero bounded constructible complex associated to a locally free integral module. -/
def integralLatticeComplex : Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.1⟧ :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj M,
    boundedConstructible_singleFunctor_zero_obj _ _ hM.isConstructibleModuleObject⟩

set_option maxHeartbeats 1500000 in
/-- Rationalization of the degree-zero lattice complex recovers the lisse complex if the
underived extension of scalars recovers the condensed lisse module. -/
def integralLatticeRationalizationIso [CompactSpace X] [QuasiSeparatedSpace X]
    (F : LisseSheaf ℓ X)
    (e : (Mod.extendScalars (coefficientMap (integersToPadicAlgCl ℓ E) X)).obj M ≅
      (adicSheafEquivCondensedMod ℓ X).functor.obj F.obj) :
    (integralConstructibleToPadicAlgCl ℓ E X).obj (integralLatticeComplex ℓ E hM) ≅
      lisseComplex ℓ X F := by
  refine (boundedConstructible _).fullyFaithfulι.preimageIso ?_
  let a := padicIntegersToPadicSubfield X ℓ E
  let b := padicSubfieldRingObjToPadicAlgCl X ℓ E
  let c := coefficientMap (integersToPadicAlgCl ℓ E) X
  have h : a ≫ b = c := (Functor.map_comp (upperStarFromPoint X) _ _).symm
  letI : SymmetricCategory (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) :=
    { toBraidedCategory := sheafBraidedCategory Ab X
      symmetry := (sheafSymmetricCategory (A := Ab.{u + 1}) X).symmetry }
  exact ((Mod.derivedExtendScalarsCompIso a b c h).app
      ((DerivedCategory.singleFunctor _ 0).obj M)).symm ≪≫
    (Mod.extendScalars c).leftDerivedFunctorSingleFunctorIsoOfFlat hM.flat ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e

set_option maxHeartbeats 1000000 in
/-- The residue of the degree-zero lattice complex is the degree-zero ordinary residue sheaf. -/
def integralLatticeResidueIso :
    (derivedReduction X ℓ E.1).obj (integralLatticeComplex ℓ E hM).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj ((residueFieldModuleSheaf X ℓ E.1).obj
        ((Mod.extendScalars (padicIntegersToResidueField X ℓ E.1)).obj M)) := by
  let ρ := Mod.extendScalars (padicIntegersToResidueField X ℓ E.1)
  let S := residueFieldModuleSheaf X ℓ E.1
  exact S.mapDerivedCategory.mapIso (ρ.leftDerivedFunctorSingleFunctorIsoOfFlat hM.flat) ≪≫
    (S.mapDerivedCategorySingleFunctor 0).app (ρ.obj M)

set_option maxHeartbeats 1400000 in
/-- An étale identification of the ordinary residue sheaf supplies the étale comparison
for derived reduction. -/
def integralLatticeEtaleReductionIso
    (B : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)))
    (e : (residueFieldModuleSheaf X ℓ E.1).obj
        ((Mod.extendScalars (padicIntegersToResidueField X ℓ E.1)).obj M) ≅
      (comparisonUpperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)) X).obj B) :
    (derivedReduction X ℓ E.1).obj (integralLatticeComplex ℓ E hM).obj ≅
      D(ν^*(X)[ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)]).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj B).obj := by
  let ν := comparisonUpperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)) X
  exact integralLatticeResidueIso ℓ E hM ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e ≪≫
    ((ν.mapDerivedCategorySingleFunctor 0).app B).symm ≪≫
    ν.mapDerivedCategory.mapIso ((DerivedCategory.Plus.singleFunctorιIso _ 0).symm.app B)

end Langlands.Henniart.Laumon
