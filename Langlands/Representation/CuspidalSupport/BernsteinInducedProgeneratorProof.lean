import Langlands.Representation.Exponents.SupercuspidalFiniteTypeNoetherianReduction
import Langlands.Representation.Exponents.LeviInductionFiniteTypeReduction
import Langlands.Representation.Exponents.RepresentedCuspidalRemainderSplittingReduction
import Langlands.Representation.Exponents.FiniteProperParabolicSupercuspidalTestProof
import Langlands.Representation.Exponents.LeviJacquetFiniteTypeProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaFinitenessReduction
import Langlands.Representation.CuspidalSupport.RationalSummandHomEquivalenceProof
import Langlands.Representation.CuspidalSupport.RationalSummandEndNoetherianProof
import Langlands.Representation.CuspidalSupport.RationalNormKernelUniformSupportProof
import Langlands.Representation.CuspidalSupport.RationalNormKernelTwistEquivalenceProof
import Langlands.Representation.CompactCoefficient.UniformSupportFinitenessProof
import Langlands.Representation.Exponents.LeviJacquetInductionSupercuspidalFiltrationProof
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof

import Langlands.Representation.CuspidalSupport.SmoothProjectivityFromDual
import Langlands.Representation.CuspidalSupport.BernsteinBlockJacquetFaithfulProof
import Langlands.Representation.CuspidalSupport.BernsteinInducedProgeneratorReduction

/-! # Renard VI.10.1, Theorem: the induced Bernstein progenerator -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact
open Langlands.Aubert.General Langlands.Aubert.General.RepresentedParabolic
open Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe u v

private theorem normKernelFixedLevelFinite : RationalNormKernelFixedLevelFinitenessStatement.{u, v} := by
  intro k _ _ _ _ G hG T i hi
  have := hG.isAffineHom
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
  have := rationalPoint_isTopologicalGroup k G
  intro _ _ _ ν hν hStd hRoots hU K hK
  let H := Plancherel.rationalCommonNormKernel G
  have : LocallyCompactSpace H := (Plancherel.isOpen_rationalCommonNormKernel G).locallyCompactSpace
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let haar : Measure H := Measure.haar
  exact CompactCoefficientClass.fixedStratum_finite_of_uniformSupport haar K hK
    (rationalNormKernelUniformSupport k G hG T i hi ν hν hStd hRoots hU K hK)

private theorem cuspidalInertiaFinite : RationalCuspidalInertiaFinitenessStatement.{u, v} :=
  rationalCuspidalInertiaFiniteness_of_jointBasis normKernelFixedLevelFinite
    rationalNormKernelTwistEquivalence jointSpecialCompactBasisExistence

private theorem cuspidalRemainderSplitting : RepresentedCuspidalRemainderSplittingStatement.{u, v} :=
  representedCuspidalRemainderSplitting_of_fixedLevelFiniteness normKernelFixedLevelFinite
    parabolicDynamic smoothMaximalSplitTorusConjugacy standardCocharacter relativeRootSystem
    jointSpecialCompactBasisExistence

private theorem smoothRepNoetherianForProgenerator : SmoothRepNoetherianCategoryStatement.{u, v} :=
  smoothRepNoetherianCategory_of_blockInputs standardCocharacter relativeRootSystem
    rationalCuspidalInertiaDecomposition cuspidalInertiaFinite rationalNormKernelFiniteRestriction
    rationalSummandHomEquivalence rationalSummandEndNoetherian leviJacquetFiniteType
    cuspidalRemainderSplitting finiteProperParabolicSupercuspidalTest

private theorem inductionFiniteTypeForProgenerator : LeviInductionFiniteTypeStatement.{u, v} :=
  leviInductionFiniteType_of_inputs smoothRepNoetherianForProgenerator
    representedGeometricLemma leviJacquetFiniteType cuspidalRemainderSplitting
    finiteProperParabolicSupercuspidalTest

section Represented

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G P M N : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

private local instance : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

set_option maxHeartbeats 800000 in
private theorem projective_leviInduction_of_finite_projective (hG : IsConnectedReductive G)
    (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r)) :
    letI := leviPointTopology l hl
    ∀ B : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
    Projective B → Module.Finite (MonoidAlgebra ℂ (rationalPoints M)) B.representation.asModule →
    Projective ((leviInductionFunctor p l r hp hr hl hmul).obj B) := by
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro B hB hBfinite
  have : Projective B := hB
  let I := leviInductionFunctor.{u, max u v} p l r hp hr hl hmul
  let J := leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul
  have : J.PreservesMonomorphisms := leviJacquetFunctor_preservesMonomorphisms hG p l r hp hl hr hmul
  have hDB : Injective B.contragredient := SmoothRep.injective_contragredient_of_projective B
    (compactOpenCofinal_of_nonarchimedean (rationalPoints M))
  have hIDB : Injective (I.obj B.contragredient) :=
    (leviFirstAdjointnessAdjunction.{u, v} p l r hp hl hr hmul).map_injective _ hDB
  obtain ⟨e⟩ := nonempty_leviInductionContragredientIso.{u, v} hG p l r hp hl hr hmul
  have : Injective (I.obj B).contragredient := Injective.of_iso (e.app (Opposite.op B)).symm hIDB
  have hNoetherian (A : SmoothRep.{0, u, max u v} ℂ (rationalPoints G))
      (hA : Module.Finite (MonoidAlgebra ℂ (rationalPoints G)) A.representation.asModule) :
      IsNoetherian (MonoidAlgebra ℂ (rationalPoints G)) A.representation.asModule :=
    (SmoothRep.renardNoetherian_iff A).mp
      ((smoothRepNoetherianForProgenerator.{u, max u v} k G hG).2 A
        ((SmoothRep.renardFiniteType_iff A).mpr hA))
  exact SmoothRep.projective_of_finite_of_dual_injective
    (compactOpenCofinal_of_nonarchimedean (rationalPoints G)) hNoetherian (I.obj B)
    (inductionFiniteTypeForProgenerator.{u, max u v} k G hG P M N p l r hp hl hr hmul B hBfinite)

set_option maxHeartbeats 800000 in
private theorem exists_nonzero_induction_of_admissible_jacquet
    (hG : IsConnectedReductive G) (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r)) :
    haveI := hl.isConnectedReductive.isAffineHom
    haveI : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
    haveI := hl.isConnectedReductive.smooth
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ (π : SmoothRep.{0, u, max u v} ℂ (rationalPoints M)), π.IsIrreducible → IsSupercuspidal π →
    ∀ (ρ₀ : SmoothRep.{0, u, max u v} ℂ (Plancherel.rationalCommonNormKernel M)), ρ₀.IsIrreducible →
    ∀ (j : ρ₀ ⟶ SmoothRep.restrictSubgroup (Plancherel.rationalCommonNormKernel M) π),
      Function.Injective (SmoothRep.hom j) →
    ∀ (A : SmoothRep.{0, u, max u v} ℂ (rationalPoints G)), A.IsAdmissible →
    ∀ (f : rationalNormKernelSummandInduction M ρ₀ ⟶
      (leviJacquetFunctor p l r hp hr hl hmul).obj A), f ≠ 0 →
    ∃ g : (leviInductionFunctor p l r hp hr hl hmul).obj
        (rationalNormKernelSummandInduction M ρ₀) ⟶ A, g ≠ 0 := by
  have := hl.isConnectedReductive.isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have := hl.isConnectedReductive.smooth
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  intro π hπ hsc ρ₀ hρ₀ j hj A hA f hf
  let B := rationalNormKernelSummandInduction M ρ₀
  let O := oppositeLeviParabolic hG p l hp hl
  have hconj : (Iso.refl M).hom ≫ O.levi ≫ O.inclusion = l ≫ p ≫ (G.innerIso 1).hom := by
    rw [Iso.refl_hom, Category.id_comp, G.innerIso_one_hom, Category.comp_id, O.levi_comp]
  have he : ∀ x : rationalPoints M, ContinuousMulEquiv.refl _ x =
      rationalPoints.map (Iso.refl M).inv x := by
    intro x
    rw [Iso.refl_inv, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rfl
  obtain ⟨ψ⟩ := inducedProgeneratorIndependence.{u, max u v} k G hG
    P M N O.parabolic M O.radical p l r hp hl hr hmul
    O.inclusion O.levi O.unipotent O.isParabolic O.isLevi O.isRadical O.multiplication
    1 (Iso.refl M) hconj (ContinuousMulEquiv.refl _) he π hπ hsc ρ₀ hρ₀ j hj
  let OI := leviInductionFunctor.{u, max u v} O.inclusion O.levi O.unipotent O.isParabolic
    O.isRadical O.isLevi O.multiplication
  let iso := ψ ≪≫ OI.mapIso (smoothRepPullbackReflIso B)
  let cmp := oppositeLeviInductionHomEquivJacquetOfAdmissible.{u, v} hG
    p l r hp hl hr hmul O A hA B
  let g := cmp.symm f
  have hg : g ≠ 0 := fun hz => hf (cmp.symm.injective (hz.trans (map_zero _).symm))
  exact ⟨iso.hom ≫ g, fun hz => hg
    ((@Preadditive.IsIso.comp_left_eq_zero _ _ _ _ _ _ iso.hom g iso.isIso_hom).mp hz)⟩

end Represented

section Standard

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

private local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
private local instance : T2Space F := Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
private local instance : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
private local instance (I : Finset (SimpleRoot i ν)) :
    IsClosedImmersion (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left :=
  Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I)
private local instance (I : Finset (SimpleRoot i ν)) :
    IsAffine (bernsteinLeviScheme i ν I).X.left :=
  isAffine_of_isAffineHom (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left
private local instance (I : Finset (SimpleRoot i ν)) :
    LocallyOfFiniteType (bernsteinLeviScheme i ν I).X.hom := by
  rw [← (Standard.leviHom i ν (rootSet i ν I)).hom.hom.w]
  infer_instance
private local instance (I : Finset (SimpleRoot i ν)) :
    TopologicalSpace (rationalPoints (bernsteinLeviScheme i ν I)) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)

set_option maxHeartbeats 1000000 in
private theorem exists_nonzero_inducedProgenerator_hom
    (a : BernsteinCuspidalDatum.{u, max u v} i ν family)
    (ρ₀ : SmoothRep.{0, u, max u v} ℂ
      (Plancherel.rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)))
    (hρ₀ : ρ₀.IsIrreducible)
    (j : ρ₀ ⟶ SmoothRep.restrictSubgroup
      (Plancherel.rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)) a.representation)
    (hj : Function.Injective (SmoothRep.hom j))
    (A : BernsteinSaturatedBlock.{u, v} i ν family (bernsteinInertialClass i ν family a))
    (hA : A.obj.IsIrreducible) :
    ∃ f : (normalizedInductionFunctor (family.decomposition a.roots)
          (family.closedUnipotent a.roots)).obj
        (bernsteinLiteralLeviRep i ν a.roots
          (rationalNormKernelSummandInduction (bernsteinLeviScheme i ν a.roots) ρ₀)) ⟶ A.obj,
      f ≠ 0 := by
  have : A.obj.representation.IsIrreducible := hA
  have : Nontrivial A.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints G))
    A.obj.representation.asModule
  obtain ⟨f, hf⟩ := bernsteinBlockJacquetFaithful.{u, v} F G T i ν family a ρ₀ hρ₀ j hj A inferInstance
  let M := bernsteinLeviScheme i ν a.roots
  let B := rationalNormKernelSummandInduction M ρ₀
  let e := leviRationalPointHomeomorph i ν a.roots
  let p := Standard.parabolicHom i ν (rootSet i ν a.roots)
  let l := Standard.leviToParabolic i ν (rootSet i ν a.roots)
  let r := Standard.unipotentToParabolic i ν (rootSet i ν a.roots)
  let hp := bernsteinStandardRepresentativesGeometric i ν family a.roots
  let J := leviJacquetFunctor.{u, max u v} p l r hp.1 hp.2.2.1 hp.2.1 hp.2.2.2
  have hJ : bernsteinStandardFaithfulRepresentedJacquetFunctor.{u, v} i ν family a.roots = J := rfl
  let Jiso : J.obj A.obj ≅ (bernsteinStandardLiteralJacquetFunctor.{u, v}
      i ν family a.roots).obj A.obj :=
    hJ ▸ bernsteinStandardFaithfulRepresentedJacquetIso.{u, v} i ν family a.roots A.obj
  let eB := smoothRepPullbackPullbackSymmIso e B
  let fRep : SmoothRep.pullback e (SmoothRep.pullback e.symm B) ⟶
      (bernsteinStandardLiteralJacquetFunctor.{u, v} i ν family a.roots).obj A.obj :=
    (SmoothRep.pullbackFunctor e).map f
  have hfRep : fRep ≠ 0 := by
    obtain ⟨x, hx⟩ := (smoothRep_ne_zero_iff_exists_apply_ne_zero f).mp hf
    exact (smoothRep_ne_zero_iff_exists_apply_ne_zero fRep).mpr ⟨x, hx⟩
  let homTransport := Linear.homCongr ℂ eB Jiso.symm
  let h := homTransport fRep
  have hh : h ≠ 0 := fun hz => hfRep (homTransport.injective (hz.trans (map_zero _).symm))
  let L := leviInductionFunctor.{u, max u v} p l r hp.1 hp.2.2.1 hp.2.1 hp.2.2.2
  have hL : bernsteinStandardRepresentedInductionFunctor.{u, v} i ν family a.roots = L := rfl
  have hAadm := rationalPointsIrreducibleAdmissible.{u, max u v} F G family.connectedReductive A.obj hA
  have hgen := exists_nonzero_induction_of_admissible_jacquet.{u, v}
    family.connectedReductive p l r hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    a.representation a.irreducible (a.isSupercuspidal i ν family) ρ₀ hρ₀ j hj A.obj
    hAadm (by with_reducible exact h) (by with_reducible exact hh)
  have hex : ∃ g : (bernsteinStandardRepresentedInductionFunctor.{u, v} i ν family a.roots).obj
      B ⟶ A.obj, g ≠ 0 := by
    rw [hL]
    obtain ⟨g, hg⟩ := hgen
    refine ⟨?_, ?_⟩
    · with_reducible exact g
    · with_reducible exact hg
  obtain ⟨g, hg⟩ := hex
  let iIso := bernsteinStandardRepresentedInductionIso.{u, v} i ν family a.roots B
  let f := iIso.inv ≫ g
  have hf : f ≠ 0 := fun hz => hg
    ((@Preadditive.IsIso.comp_left_eq_zero _ _ _ _ _ _ iIso.inv g iIso.isIso_inv).mp hz)
  refine ⟨?_, ?_⟩
  · with_reducible exact f
  · intro hz
    apply hf
    with_reducible exact hz

end Standard

set_option maxHeartbeats 1000000 in
/-- The normalized induction of the norm-kernel summand induction is a finitely generated
projective generator in the Bernstein block of the cuspidal datum. -/
theorem bernsteinInducedProgeneratorTheorem : BernsteinInducedProgeneratorStatement.{u, v} := by
  intro F _ _ _ _ G _ _ T i ν _ _ family a
  have : IsClosedImmersion (Standard.leviHom i ν (rootSet i ν a.roots)).hom.hom.left :=
    Standard.isClosedSubgroup_leviHom i ν _
  have : IsAffine (bernsteinLeviScheme i ν a.roots).X.left :=
    isAffine_of_isAffineHom (Standard.leviHom i ν (rootSet i ν a.roots)).hom.hom.left
  have : LocallyOfFiniteType (bernsteinLeviScheme i ν a.roots).X.hom := by
    rw [← (Standard.leviHom i ν (rootSet i ν a.roots)).hom.hom.w]
    infer_instance
  intro ρ₀ hρ₀ j hj
  let hJoint := jointSpecialCompactBasisExistence.{u}
  have hmem := bernsteinInducedProgenerator_mem.{u, v} i ν family
    leviInductionNoSupercuspidalSubquotient hJoint a ρ₀ j hj
  let B := rationalNormKernelSummandInduction (bernsteinLeviScheme i ν a.roots) ρ₀
  have hB := projective_rationalNormKernelSummandInduction_of_datum.{u, v} i ν family hJoint a ρ₀ j hj
  have hBfinite := finite_rationalNormKernelSummandInduction (bernsteinLeviScheme i ν a.roots) ρ₀ hρ₀
  let hP := bernsteinStandardRepresentativesGeometric i ν family a.roots
  have : T2Space F := Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
  have hprojRep := projective_leviInduction_of_finite_projective.{u, v} family.connectedReductive
    (Standard.parabolicHom i ν (rootSet i ν a.roots))
    (Standard.leviToParabolic i ν (rootSet i ν a.roots))
    (Standard.unipotentToParabolic i ν (rootSet i ν a.roots))
    hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 B hB hBfinite
  have hProj : Projective (bernsteinInducedProgenerator.{u, v} i ν family a ρ₀) :=
    Projective.of_iso (bernsteinStandardRepresentedInductionIso i ν family a.roots B) hprojRep
  have := hProj
  refine ⟨hmem, bernsteinSaturatedBlock_lift_of_projective i ν family _ _ hProj,
    finite_bernsteinInducedProgenerator_of_leviInductionFiniteType.{u, v} i ν family
      inductionFiniteTypeForProgenerator a ρ₀ hρ₀, ?_⟩
  intro X Y f g hfg
  have hn : f.hom - g.hom ≠ 0 := fun hz => hfg (ObjectProperty.hom_ext _ (sub_eq_zero.mp hz))
  obtain ⟨s, hs⟩ := SmoothRep.exists_comp_ne_zero_of_projective_subquotients
    (bernsteinInducedProgenerator.{u, v} i ν family a ρ₀) (f.hom - g.hom) hn (fun D hD hDY => by
      let D' : BernsteinSaturatedBlock.{u, v} i ν family (bernsteinInertialClass i ν family a) :=
        ⟨D, fun C hC hCD => Y.property C hC (smoothSubquotientTransitivity ℂ _ _ _ _ hCD hDY)⟩
      exact exists_nonzero_inducedProgenerator_hom.{u, v} i ν family a ρ₀ hρ₀ j hj D' hD)
  refine ⟨ObjectProperty.homMk s, fun hz => hs ?_⟩
  have hz' : s ≫ f.hom = s ≫ g.hom := congrArg (fun t => t.hom) hz
  rw [Preadditive.comp_sub, hz', sub_self]

end Langlands.CuspidalSupport
