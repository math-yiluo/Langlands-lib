import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTargetComparison

/-! # The target compact comparison in the dynamic presentation of the ambient points -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence TranslatedCoefficientValue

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

set_option hygiene false in
local notation "H" => rationalPoints G
set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "g" => (nK : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "B" A:max => dynamicInducing r (A).val.obj
set_option hygiene false in
local notation "zg" => ActualConjugateLeviV3.unitaryConjugateParameter χ g
set_option hygiene false in
local notation "eT" => m.unitaryCoordinates.toMulEquiv
set_option hygiene false in
local notation "Az" z:max => unitaryOrbitParameterRepresentative m.normCharacters π eT z
set_option hygiene false in
local notation "A₀" => baseRepresentative m π
set_option hygiene false in
local notation "c" z:max => dynamicParameter m r z
set_option hygiene false in
local notation "Tz" z:max s:max => targetTwistEquiv m d hP n π r z s
set_option hygiene false in
local notation "TrT" z:max s:max =>
  representativeTransport χg hG K P₁ (zg (s * c z)) (zg s) (Tz z s)
set_option hygiene false in
local notation "ucT" s:max =>
  unitaryChart χg hG (conjugateRepresentation χ g (B (A₀))) K d.isCompact P₁ (zg s)
set_option hygiene false in
local notation "zs" z:max => (conjugateUnitaryCoordinates m m' hP K n).symm z
set_option hygiene false in
local notation "pCR'" z:max => parameterCompactRestriction (π := conjugateBase hP K n π)
  (decomposition q) (isClosed_radical q) m'.unitaryCoordinates.toMulEquiv d'.compact
  (isClosed_parabolic q) d'.isCompact m'.continuous_normCharacters d'.projection_continuous
  d'.factorization z
set_option hygiene false in
local notation "Wg" => ActualCommonLeviCompactTensor.compactFiber χg K (P₁).cocharacter
  (P₁).centralizer_eq (conjugateRepresentation χ g (B (A₀)))
set_option hygiene false in
local notation "Pic" => ProductInducedCompactPicture (decomposition q) d'.compact
  (conjugateBase hP K n π).obj
set_option hygiene false in
local notation "transportAt" z:max =>
  productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
    (conjugateParameterInducingEquiv m m' hP K n π z)

set_option hygiene false in
local notation "gD" => (@Subtype.val (RationalPoint F G.X)
  (fun x => @Membership.mem (RationalPoint F G.X)
    (@OpenSubgroup (RationalPoint F G.X) _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace)
    (@SetLike.instMembership _ _ (@OpenSubgroup.instSetLike _ _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace))
    K x) nK)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χgD" => (χ ≫ (G.innerIso gD).hom)
set_option hygiene false in
local notation "zgD" => ActualConjugateLeviV3.unitaryConjugateParameter χ gD
set_option hygiene false in
local notation "TrTD" z:max s:max =>
  @representativeTransport _ _ _ _ _ _ _ _ χgD hG K P₁ (conjugateRepresentation χ gD (B (A₀)))
    (conjugateRepresentation χ gD (B (Az z))) (zgD (s * c z)) (zgD s) (Tz z s)
set_option hygiene false in
local notation "WD₀" => ActualCommonLeviCompactTensor.compactFiber χgD K (P₁).cocharacter
  (P₁).centralizer_eq (conjugateRepresentation χ gD (B (A₀)))
set_option hygiene false in
local notation "WD" => ActualCommonLeviCompactTensor.compactFiber χgD K (P₁).cocharacter
  (P₁).centralizer_eq (conjugateRepresentation χ gD (dynamicInducing r π.obj))

set_option hygiene false in
local notation "ucD₀" s:max =>
  unitaryChart χgD hG (conjugateRepresentation χ gD (B (A₀))) K d.isCompact P₁ (zgD s)

set_option backward.isDefEq.respectTransparency.types false in
/-- The chain of `targetChartEquivAt_one_eq_chain`, written with the dynamic
presentation of the compact lift point, is the base target chart. -/
theorem targetChartEquivBase_eq_chain (z : Fin (rationalImageRank m'.scheme) → Circle) :
    ((ucD₀ (1 * c (zs z))).symm.trans (TrTD (zs z) 1).toLinearEquiv).trans
      ((targetFiberEquiv r r' d d' hP n (Az (zs z)).val.obj).toLinearEquiv.trans
        ((transportAt z).toLinearEquiv.trans
          (parameterFiberCompactEquiv m' d' (conjugateBase hP K n π) z))) =
      targetChartEquivBase m m' d d' hP n π r r' hK := by
  unfold targetChartEquivBase
  with_reducible_and_instances exact targetChartEquivAt_one_eq_chain m m' d d' hP n π r r' hK z

set_option backward.isDefEq.respectTransparency.types false in
/-- The target compact restriction of the transported library target fiber
identification of the twist transport is the target chart of the dynamic
compact chart. -/
theorem targetCompactAt_comparison (z : Fin (rationalImageRank m'.scheme) → Circle)
    (Y : ActualCommonLeviCoherence.fiber χgD
      (conjugateRepresentation χ gD (dynamicInducing r π.obj)) K P₁ (zgD (1 * c (zs z)))) :
    parameterFiberCompactEquiv m' d' (conjugateBase hP K n π) z
        ((transportAt z) (targetFiberEquiv r r' d d' hP n (Az (zs z)).val.obj
          ((TrTD (zs z) 1) Y))) =
      targetChartEquiv m m' d d' hP n π r r' hK
        (unitaryChart χgD hG (conjugateRepresentation χ gD (dynamicInducing r π.obj)) K
          d.isCompact P₁ (zgD (1 * c (zs z))) Y) := by
  have hChart :=
    (congrArg (fun w => parameterFiberCompactEquiv m' d' (conjugateBase hP K n π) z
        ((transportAt z) (targetFiberEquiv r r' d d' hP n (Az (zs z)).val.obj
          ((TrTD (zs z) 1) w))))
        (LinearEquiv.symm_apply_apply (ucD₀ (1 * c (zs z))) Y).symm).trans
      (DFunLike.congr_fun (targetChartEquivBase_eq_chain m m' d d' hP n π r r' hK z)
        ((ucD₀ (1 * c (zs z))) Y))
  unfold targetChartEquiv
  dsimp (config := { instances := true }) only [baseRepresentative] at hChart ⊢
  with_reducible_and_instances exact hChart

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
