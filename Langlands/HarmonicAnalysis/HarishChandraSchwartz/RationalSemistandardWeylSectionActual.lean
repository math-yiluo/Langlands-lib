import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionFibers

/-! # Existence and independence of actual semistandard Weyl fiber comparisons -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (m : LeviModel p) (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (hK : d'.compact = d.compact)
  (D : LeviNormalization r.hom (dynamicInducing r π.obj))

set_option hygiene false in
local notation "Ω" => UnitaryOrbitRepresentative m.normCharacters π
set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "g" => (nK : rationalPoints G)
set_option hygiene false in
local notation "P₀" => sourceParabolic r d
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "B" A:max => dynamicInducing r (A).val.obj
set_option hygiene false in
local notation "Db" A:max => representativeNormalization m r π D A
set_option hygiene false in
local notation "Dg" A:max => conjugateNormalization (Db A) g

/-- A certified comparison at an actual orbit representative, with the source
quotient measure of the base object and its conjugate target measure. -/
abbrev CertifiedRepresentativeComparison (A : Ω) :=
  ActualComparison χ hG (B A) K d.isCompact nK (Db A) (Dg A) P₀ P₁

variable (A : Ω)

/-- The underlying unitary family of the certified representative comparison. -/
def certifiedUnitaryFamily
    (U : CertifiedRepresentativeComparison m d d' hP n π r r' hK D A) :
    ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ g (B A) K K P₀ P₁ := by
  with_reducible_and_instances exact U.val

private theorem exists_certified (h : HasIntrinsicSourceNormalization d π r D) :
    Nonempty (CertifiedRepresentativeComparison m d d' hP n π r r' hK D A) :=
  existenceLaw χ hG (B A) K d.isCompact (Db A)
    (hasSourceNormalization_normalizationAt d r π D h (B A) _ _)
    nK (Dg A) P₀ P₁ (compatibleHaar_conjugateNormalization (Db A) K nK)

/-- Each intrinsic fiber has an actual comparison obtained from the normalized
regular continuation of its inducing representative. -/
theorem exists_actualFamily (h : HasIntrinsicSourceNormalization d π r D) :
    ∃ T : ComparisonFamily m d hP n π, IsActualFamily m d d' hP n π r r' hK D T := by
  let U (A : Ω) := Classical.choice (exists_certified m d d' hP n π r r' hK D A h)
  let T (A : Ω) := comparisonAtOne r r' d d' hP n hK A.val.obj
    (certifiedUnitaryFamily m d d' hP n π r r' hK D A (U A))
  refine ⟨T, h, fun A => ?_⟩
  refine ⟨dynamicInducing_squareIntegrable m r π D A,
    dynamicInducing_isIrreducible r A.val, Dg A, U A, ?_⟩
  rfl

/-- An actual comparison witness can be read with the canonical source and
target normalizations. -/
theorem actualFamily_certified (T : ComparisonFamily m d hP n π)
    (hT : IsActualFamily m d d' hP n π r r' hK D T) :
    ∃ U : CertifiedRepresentativeComparison m d d' hP n π r r' hK D A,
      HEq (T A) (comparisonAtOne r r' d d' hP n hK A.val.obj
        (certifiedUnitaryFamily m d d' hP n π r r' hK D A U)) := by
  obtain ⟨hB, hi, d₁, U, hU⟩ := hT.2 A
  have hd₁ : d₁ = Dg A :=
    eq_conjugateNormalization_of_compatibleHaar (Db A) K nK d₁ U.property.2.1
  have hU' : IsActualComparison χ hG (B A) K d.isCompact nK (Db A) (Dg A)
      P₀ P₁ U.val := by
    rw [← hd₁]
    exact U.property
  refine ⟨⟨U.val, hU'⟩, hU.trans ?_⟩
  rfl

/-- Actual comparison maps between the intrinsic coefficient fibers are bijective. -/
theorem actualFamily_bijective (T : ComparisonFamily m d hP n π)
    (hT : IsActualFamily m d d' hP n π r r' hK D T) :
    Function.Bijective (T A) := by
  obtain ⟨U, hU⟩ := actualFamily_certified m d d' hP n π r r' hK D A T hT
  let V := certifiedUnitaryFamily m d d' hP n π r r' hK D A U
  have hb := (U.property.2.2.choose_spec.2.2 1).1
  have hV : Function.Bijective (V 1) := by
    unfold V certifiedUnitaryFamily
    with_reducible_and_instances exact hb
  have h : T A = comparisonAtOne r r' d d' hP n hK A.val.obj V := eq_of_heq hU
  rw [h]
  exact (targetFiberEquiv r r' d d' hP n A.val.obj).bijective.comp
    (hV.comp (sourceFiberEquiv r d A.val.obj).symm.bijective)

/-- Pointwise reading in the intrinsic fibers is independent of the chosen
continuation and Haar witnesses. -/
theorem actualFamily_eq (T U : ComparisonFamily m d hP n π)
    (hT : IsActualFamily m d d' hP n π r r' hK D T)
    (hU : IsActualFamily m d d' hP n π r r' hK D U) :
    T = U := by
  funext A
  obtain ⟨X, hX⟩ := actualFamily_certified m d d' hP n π r r' hK D A T hT
  obtain ⟨Y, hY⟩ := actualFamily_certified m d d' hP n π r r' hK D A U hU
  have hXY : X = Y := Subtype.ext
    (presentationIndependence χ hG (B A) K d.isCompact (Db A) nK (Dg A) P₀ P₁ X Y)
  subst Y
  exact eq_of_heq (hX.trans hY.symm)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
