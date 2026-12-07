import Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescent
import Langlands.Cohomology.ArtinComparison.LocallyFreeUnderPullback
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeAlgebraization
import Langlands.Cohomology.ArtinComparison.ProjectiveModuleDirectImageComparison
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeQuotient
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UniversalDirectImage
import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk

/-! # Algebraization of vector bundles by projective modification -/

noncomputable section

open AlgebraicGeometry CategoryTheory SheafOfModules TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_holomorphicScalarComparison_of_iso (f : Y ⟶ X)
    (e : unit (complexHolomorphicRings X) ≅
      (complexModulePushforward f).obj (unit (complexHolomorphicRings Y))) :
    IsIso (unitToPushforwardObjUnit (complexHolomorphicRingMap f)) := by
  apply (Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_unitToPushforwardObjUnit_iff
    (complexHolomorphicRingMap f)).2
  intro U
  let A := complexHolomorphicSections X U.unop
  let B := complexHolomorphicSections Y ((Opens.map (complexPointMap f)).obj U.unop)
  let scalar : A →+* B := (complexHolomorphicSectionsPullback f U.unop).toRingHom
  let algebra : Algebra A B := scalar.toAlgebra
  let sectionIso : A ≃ₗ[A] B := ((evaluation (complexHolomorphicRings X) U).mapIso e).toLinearEquiv
  exact bijective_algebraMap_of_linearEquiv sectionIso

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
private def complexAnalytificationUnitIso (Z : Over (Spec (.of ℂ))) :
    (complexModuleAnalytification Z).obj (unit Z.left.ringCatSheaf) ≅
      unit (complexHolomorphicRings Z) := by
  letI : (Opens.map (complexPointToScheme Z)).IsContinuous
      (Opens.grothendieckTopology Z.left.toTopCat) (Opens.grothendieckTopology (complexPoints Z)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map (complexPointToScheme Z))
      (coverPreserving_opens_map (complexPointToScheme Z))
  exact asIso (pullbackObjUnitToUnit (F := Opens.map (complexPointToScheme Z))
    (J := Opens.grothendieckTopology Z.left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints Z)) (complexAnalytificationRingMap Z))

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The holomorphic scalar sheaf of the target identifies with direct image of
the source scalar sheaf if the algebraic scalar map and degree-zero comparison
on the structure sheaf are isomorphisms. -/
def complexHolomorphicUnitIso (f : Y ⟶ X) [IsIso f.left.c]
    [IsIso ((complexModuleDirectImageComparison f).app (unit Y.left.ringCatSheaf))] :
    unit (complexHolomorphicRings X) ≅
      (complexModulePushforward f).obj (unit (complexHolomorphicRings Y)) := by
  have : IsIso (unitToPushforwardObjUnit f.left.toRingCatSheafHom) :=
    (Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_isIso_unitToPushforwardObjUnit
      f.left).mp inferInstance
  let e := (complexAnalytificationUnitIso X).symm ≪≫
    (complexModuleAnalytification X).mapIso (asIso (unitToPushforwardObjUnit f.left.toRingCatSheafHom)) ≪≫
    asIso ((complexModuleDirectImageComparison f).app (unit Y.left.ringCatSheaf)) ≪≫
    (complexModulePushforward f).mapIso (complexAnalytificationUnitIso Y)
  have : IsIso (unitToPushforwardObjUnit (complexHolomorphicRingMap f)) :=
    isIso_holomorphicScalarComparison_of_iso f e
  exact asIso (unitToPushforwardObjUnit (complexHolomorphicRingMap f))

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- An algebraic model of the inverse image induces an algebraic model of a
finite locally free module by direct image, when both comparison maps needed
for direct image are isomorphisms. -/
def complexModuleDirectImageAlgebraizationIso (f : Y ⟶ X) (F : Y.left.Modules)
    {M : SheafOfModules.{0} (complexHolomorphicRings X)} (hM : IsFiniteLocallyFreeModule M)
    (e : (complexModuleAnalytification Y).obj F ≅ (complexModulePullback f).obj M)
    [IsIso ((complexModuleDirectImageComparison f).app F)]
    [IsIso (unitToPushforwardObjUnit (complexHolomorphicRingMap f))] :
    (complexModuleAnalytification X).obj ((Scheme.Modules.pushforward f.left).obj F) ≅ M :=
  asIso ((complexModuleDirectImageComparison f).app F) ≪≫
    (complexModulePushforward f).mapIso e ≪≫
    (hM.pullbackUnitIso (complexHolomorphicRingMap f)).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Reduce the quotient assertion to projective GAGA and local freeness descent
using projective morphisms from reduced projective schemes with unchanged
direct image of scalars. -/
theorem properAnalyticLocallyFreeQuotient_of_projective
    (algebraize : ProjectiveAnalyticLocallyFreeAlgebraizationStatement)
    (compare : ProjectiveModuleDirectImageComparisonStatement)
    (descend : AnalyticLocallyFreeDescentStatement)
    (modification :
      ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [IsProper X.hom],
        ∃ (Y : Over (Spec (.of ℂ))) (f : Y ⟶ X), IsReduced Y.left ∧
          IsProjectiveMorphism Y.hom ∧ IsProjectiveMorphism f.left ∧ IsIso f.left.c) :
    ProperAnalyticLocallyFreeQuotientStatement := by
  intro X _ _ M hM
  obtain ⟨Y, f, hredY, hprojY, hprojf, hscalar⟩ := modification X
  have : IsReduced X.left := by
    have : IsNormal (Spec (.of ℂ)) :=
      isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed ℂ)
    have := isNormal_of_smooth X.hom
    infer_instance
  have : IsProper Y.hom := isProper_of_isProjectiveMorphism _ hprojY
  have : IsProper f.left := isProper_of_isProjectiveMorphism _ hprojf
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  obtain ⟨F, hF, ⟨e⟩⟩ :=
    algebraize Y hprojY ((complexModulePullback f).obj M)
      (hM.pullback (complexHolomorphicRingMap f))
  have : (unit Y.left.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have scalarComparison := compare Y X f hprojf (unit Y.left.ringCatSheaf) ‹_›
  have analyticScalar : IsIso (unitToPushforwardObjUnit (complexHolomorphicRingMap f)) :=
    (complexHolomorphicUnitIso f).isIso_hom
  have moduleComparison := compare Y X f hprojf F hF
  let G := (Scheme.Modules.pushforward f.left).obj F
  have cohG : G.IsCoherent := ProperCoherenceWitness.isCoherent_pushforward f.left F
  have fpG := isFinitePresentation_of_isCoherent G
  let b := complexModuleDirectImageAlgebraizationIso f F hM e
  have freeG : IsFiniteLocallyFreeModule G := descend X G fpG (hM.of_iso b.symm)
  exact ⟨G, b.hom, freeG, inferInstance⟩

end Langlands.Cohomology.ArtinComparison
