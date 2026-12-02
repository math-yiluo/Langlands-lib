import Langlands.Correspondence.Laumon.IntegralPointResidueComparison
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ReductionLowerStarEtaleOrigin
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.LowerStar
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekComparison
import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekIndependence

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonObj AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)

private abbrev residueCoefficients (_X : Scheme.{u}) :=
  ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)

local notation "O" => Profinite.padicIntegersRingObj ℓ E.1
local notation "F" => Profinite.continuousMapRingObj (integersResidueField ℓ E.1)
local notation "κ₀" => integersResidueField ℓ E.1
local notation "A" => residueCoefficients ℓ E

private abbrev IntegralModules (X : Scheme.{u}) :=
  Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj O X)

set_option maxHeartbeats 800000 in
private def derivedReductionOpenImmersionIso {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (K : DerivedCategory (IntegralModules ℓ E X)) :
    (derivedReduction Y ℓ E.1).obj (D((j)_!open⟦O⟧).obj K) ≅
      D((j)_!open[A X]).obj ((derivedReduction X ℓ E.1).obj K) := by
  let red := Profinite.padicIntegersRingObjToResidueField.{u} ℓ E.1
  let L := (Mod.extendScalars (padicIntegersToResidueField X ℓ E.1)).leftDerivedFunctor
  let Fᵧ := residueFieldModuleSheaf Y ℓ E.1
  letI : (finiteCoefficientModEquivalence X κ₀).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  letI : (finiteCoefficientModEquivalence Y κ₀).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  let eₓ := Functor.mapDerivedCategoryNatIso
    (residueFieldModuleSheafIsoOfSection X ℓ E.1 (residueFieldSectionFac X ℓ E.1))
  let eᵧ := Functor.mapDerivedCategoryNatIso
    (residueFieldModuleSheafIsoOfSection Y ℓ E.1 (residueFieldSectionFac Y ℓ E.1))
  exact Fᵧ.mapDerivedCategory.mapIso ((derivedOpenImmersionShriekIso red j).app K) ≪≫
    eᵧ.app (D((j)_!open⟦F⟧).obj (L.obj K)) ≪≫
    ((finiteCoefficientDerivedOpenImmersionLowerShriekIso κ₀ j).app (L.obj K)).symm ≪≫
    D((j)_!open[A X]).mapIso ((eₓ.app (L.obj K)).symm)

set_option maxHeartbeats 800000 in
private def derivedReductionLowerStarIso {X Y : Scheme.{u}} (p : X ⟶ Y)
    (K : DerivedCategory (IntegralModules ℓ E X)) (n : ℤ) [K.IsGE n] :
    (derivedReduction Y ℓ E.1).obj (R((p)_*⟦O⟧).obj K) ≅
      R((p)_*[A X]).obj ((derivedReduction X ℓ E.1).obj K) := by
  have := isIso_derivedUpperStarExtendScalarsPushHom_residueField_app ℓ E.1 p K n
  let e := asIso ((derivedUpperStarExtendScalarsPushHom
    (Profinite.padicIntegersRingObjToResidueField ℓ E.1) p).app K)
  exact (residueFieldModuleSheaf Y ℓ E.1).mapDerivedCategory.mapIso e ≪≫
    asIso ((residueFieldDerivedPushHom ℓ E.1 p).app
      ((Mod.extendScalars (padicIntegersToResidueField X ℓ E.1)).leftDerivedFunctor.obj K))

set_option maxHeartbeats 800000 in
private def derivedReductionCompactificationIso {X Y : Scheme.{u}} {a : X ⟶ Y}
    (c : Compactification a) (K : DerivedCategory (IntegralModules ℓ E X)) (n : ℤ) [K.IsGE n] :
    (derivedReduction Y ℓ E.1).obj ((rightDerivedLowerShriekOfCompactification O c).obj K) ≅
      (ProEtale.rightDerivedLowerShriekOfCompactification (A X) c).obj
        ((derivedReduction X ℓ E.1).obj K) := by
  let J := CondensedRing.openImmersionLowerShriek O c.i
  letI : (J.mapDerivedCategory.obj K).IsGE n := J.isGE_mapDerivedCategory_obj K n
  exact derivedReductionLowerStarIso ℓ E c.g (J.mapDerivedCategory.obj K) n ≪≫
    R((c.g)_*[A X]).mapIso (derivedReductionOpenImmersionIso ℓ E c.i K)

section Point

variable (k : Type u) [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

local notation "s" => (point k)
local notation "M" => A (point k).left

/-- Derived compact support of an integral constructible complex, followed by residue point
cohomology, agrees with étale compact support of a supplied bounded below realization of
its derived residue reduction. -/
def IntegralCompactResidueComparisonStatement : Prop :=
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (a : X ⟶ s) [HasCompactification a.left]
    (T : Dᵇc(X.left)⟦O⟧) (B : DerivedCategory.Plus (Sheaf X.left.smallEtaleTopology M)),
    ((derivedReduction X.left ℓ E.1).obj T.obj ≅ D(ν^*(X.left)[M]).obj B.obj) →
    Nonempty ((pointResidueCohomology ℓ E k).obj
        ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.1 a).obj T).obj ≅
      (Etale.compactlySupportedGlobalSections M a.left).obj B.obj)

set_option maxHeartbeats 1200000 in
theorem nonempty_integralCompactResidueComparison :
    IntegralCompactResidueComparisonStatement ℓ E k := by
  intro X _ _ _ a _ T B e
  let c := compactificationOverField a
  let s₀ := (point k).left
  let A₀ := A s₀
  have hT : boundedConstructible (condensedRingObj O X.left) T.obj := T.property
  let ⟨n, hn⟩ := hT.1.1
  let : T.obj.IsGE n := hn
  have hₐ : a.left = X.hom := by simpa [point] using Over.w a
  let : QuasiCompact a.left := hₐ ▸ (inferInstance : QuasiCompact X.hom)
  let : Finite (ResidueFieldCoeff.{u} ℓ E.1) :=
    inferInstanceAs (Finite (ULift.{u + 1} (integersResidueField ℓ E.1)))
  let I := PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactificationCompatibility
    ℓ E.1 c
  let Rₑ := Etale.rightDerivedLowerShriekOfCompactification A₀ c
  let Rₚ := ProEtale.rightDerivedLowerShriekOfCompactification A₀ c
  let Sₑ := Etale.rightDerivedGlobalSections A₀ s₀
  let Sₚ := ProEtale.rightDerivedGlobalSections A₀ s₀
  let Bₛ := Rₑ.obj B.obj
  have hBₛ : DerivedCategory.TStructure.t.plus Bₛ :=
    DerivedCategory.TStructure.t.plus.prop_of_iso
      ((Etale.rightDerivedLowerShriekOfCompactificationPlusCompatibility A₀ c).app B)
      ((Etale.rightDerivedLowerShriekOfCompactificationPlus A₀ c).obj B).property
  have := ProEtale.isIso_derivedComparisonAdjunction_unit_app A₀ s₀ Bₛ hBₛ
  refine ⟨(pointResidueCohomology ℓ E k).mapIso (I.app T) ≪≫ Sₚ.mapIso
    (derivedReductionCompactificationIso ℓ E c T.obj n ≪≫
      Rₚ.mapIso e ≪≫ (rightDerivedLowerShriekOfCompactificationComparisonIso A₀ c).app B) ≪≫
    ((comparisonLowerStarCompRightDerivedGlobalSectionsIso A₀ s₀).app _).symm ≪≫
    Sₑ.mapIso ((asIso ((derivedComparisonAdjunction A₀ s₀).unit.app Bₛ)).symm ≪≫
      (Etale.rightDerivedLowerShriekOfCompactificationPlusιIso
        (ResidueFieldCoeff.{u} ℓ E.1) c (HasCompactification.compactification a.left)).app B)⟩

end Point

end Langlands.Henniart.Laumon
