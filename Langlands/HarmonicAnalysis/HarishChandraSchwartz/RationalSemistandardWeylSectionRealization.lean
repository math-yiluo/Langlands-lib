import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionChartComparison

/-! # Realization of the actual Weyl comparison on smooth orbit sections -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open DynamicOppositeStandardIntertwining (normCharacters)
open ActualCommonLeviCompactTensor (compactFiber)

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
  (m : LeviModel p) (m' : LeviModel q) (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (hK : d'.compact = d.compact)
  (D : LeviNormalization r.hom (dynamicInducing r π.obj))

set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "Gpts" => RationalPoint F G.X
set_option hygiene false in
local notation "gD" => (@Subtype.val Gpts
  (fun x => @Membership.mem Gpts
    (@OpenSubgroup Gpts _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace)
    (@SetLike.instMembership _ _ (@OpenSubgroup.instSetLike _ _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace))
    K x) nK)
set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso gD).hom)
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter χ gD
set_option hygiene false in
local notation "B" => dynamicInducing r π.obj
set_option hygiene false in
local notation "Bg" => conjugateRepresentation χ gD B
set_option hygiene false in
local notation "P₀" => sourceParabolic r d
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "W" => compactFiber χg K (P₁).cocharacter (P₁).centralizer_eq Bg
set_option hygiene false in
local notation "πg" => conjugateBase hP K n π
set_option hygiene false in
local notation "c" => conjugateUnitaryCoordinates m m' hP K n
set_option hygiene false in
local notation "zS" => dynamicSourceParameter χ r.levi_eq m m' hP K n
set_option hygiene false in
local notation "cP" w:max => dynamicParameter m r w
set_option hygiene false in
local notation "Az" w:max => unitaryOrbitParameterRepresentative m.normCharacters π
  m.unitaryCoordinates.toMulEquiv w
set_option hygiene false in
local notation "TrS" w:max s:max =>
  representativeTransport χ hG K P₀ s (s * cP w) (sourceTwistEquiv m π r w s)
set_option hygiene false in
local notation "TrTD" w:max s:max =>
  @representativeTransport _ _ _ _ _ _ _ _ χg hG K P₁
    (conjugateRepresentation χ gD (dynamicInducing r (baseRepresentative m π).val.obj))
    (conjugateRepresentation χ gD (dynamicInducing r (Az w).val.obj)) (zg (s * cP w)) (zg s)
    (targetTwistEquiv m d hP n π r w s)
set_option hygiene false in
local notation "targetCompactAt" z:max => parameterFiberCompactEquiv m' d' πg z
set_option hygiene false in
local notation "transportAt" z:max =>
  productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
    (conjugateParameterInducingEquiv m m' hP K n π z)

variable
  (U : ActualComparison χ hG B K d.isCompact nK D (conjugateNormalization D gD) P₀ P₁)
  (eW : W ≃ₗ[ℂ] ProductInducedCompactPicture (decomposition q) d'.compact (πg).obj)

set_option maxHeartbeats 4000000 in
/-- If the target compact picture of a literal parameter fiber, after the
target fiber identification and the twist transport, is a fixed linear
equivalence applied to the target dynamic chart, then the actual fiber
comparison is the base compact comparison in the constant source chart and
the inverse of that equivalence. -/
theorem actualFamily_compactFibers (T : ComparisonFamily m d hP n π)
    (hT : IsActualFamily m d d' hP n π r r' hK D T)
    (hW : ∀ (z : Fin (rationalImageRank m'.scheme) → Circle)
      (Y : ActualCommonLeviCoherence.fiber χg Bg K P₁ (zg (1 * cP ((c).symm z)))),
      (targetCompactAt z) ((transportAt z) (targetFiberEquiv r r' d d' hP n
          (Az ((c).symm z)).val.obj ((TrTD ((c).symm z) 1) Y))) =
        eW (unitaryChart χg hG Bg K d.isCompact P₁ (zg (1 * cP ((c).symm z))) Y))
    (z : Fin (rationalImageRank m'.scheme) → Circle) (x : orbitFiber (Az ((c).symm z)).val) :
    eW.symm ((targetCompactAt z) ((transportAt z) (T (Az ((c).symm z)) x))) =
      baseCompactComparison d d' hP n π r r' hK D U (zS z)
        (sourceChartEquiv m d π r (parameterFiberCompactEquiv m d π ((c).symm z) x)) := by
  obtain ⟨Uw, hUw⟩ := actualFamily_certified m d d' hP n π r r' hK D (Az ((c).symm z)) T hT
  have hTw := eq_of_heq hUw
  have h₁ := (DFunLike.congr_fun hTw x).trans (comparisonAtOne_twist m d d' hP n π r r' hK D
    ((c).symm z) (certifiedBaseComparison m d d' hP n π r r' hK D U) Uw x)
  refine (congrArg (fun y => eW.symm ((targetCompactAt z) ((transportAt z) y))) h₁).trans ?_
  refine (congrArg eW.symm (hW z _)).trans ?_
  refine (eW.symm_apply_apply _).trans ?_
  exact (baseCompactComparison_sourceChartEquiv m m' d d' hP n π r r' hK D U z x).symm

include U in
/-- The same premise on the target charts gives a realizing equivalence of
smooth orbit sections. -/
theorem exists_realizes_of_targetChart (T : ComparisonFamily m d hP n π)
    (hT : IsActualFamily m d d' hP n π r r' hK D T)
    (hN : InducingNaturality m d hP n π T)
    (hW : ∀ (z : Fin (rationalImageRank m'.scheme) → Circle)
      (Y : ActualCommonLeviCoherence.fiber χg Bg K P₁ (zg (1 * cP ((c).symm z)))),
      (targetCompactAt z) ((transportAt z) (targetFiberEquiv r r' d d' hP n
          (Az ((c).symm z)).val.obj ((TrTD ((c).symm z) 1) Y))) =
        eW (unitaryChart χg hG Bg K d.isCompact P₁ (zg (1 * cP ((c).symm z))) Y)) :
    ∃ E, Realizes m m' d d' hP n π T E :=
  exists_realizes_of_dynamicCompactFibers m m' d d' hP n π r r' hK D U
    (sourceChartEquiv m d π r) eW.symm T hT hN
    (actualFamily_compactFibers m m' d d' hP n π r r' hK D U eW T hT hW)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
