import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTargetCharts
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionGluing

/-! # The target compact chart as a fixed equivalence -/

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

set_option backward.isDefEq.respectTransparency.types false in
/-- The target chart at a target torus coordinate, as an equivalence. -/
def targetChartEquivAt (z : Fin (rationalImageRank m'.scheme) → Circle) : Wg ≃ₗ[ℂ] Pic :=
  (((ucT (1 * c (zs z))).symm.trans (TrT (zs z) 1).toLinearEquiv).trans
    ((targetFiberEquiv' m d d' hP n π r r' (zs z)).toLinearEquiv.trans
      (productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
        (targetParameterEquiv m m' d hP n π z)).toLinearEquiv)).trans (pCR' z)

theorem targetChartEquivAt_apply (z : Fin (rationalImageRank m'.scheme) → Circle) (w : Wg) :
    targetChartEquivAt m m' d d' hP n π r r' hK z w = targetChart m m' d d' hP n π r r' hK z w :=
  rfl

/-- The target chart equivalence does not depend on the target torus
coordinate. -/
theorem targetChartEquivAt_eq (z z' : Fin (rationalImageRank m'.scheme) → Circle) :
    targetChartEquivAt m m' d d' hP n π r r' hK z =
      targetChartEquivAt m m' d d' hP n π r r' hK z' :=
  LinearEquiv.ext fun w => (targetChartEquivAt_apply m m' d d' hP n π r r' hK z w).trans
    ((LinearMap.congr_fun (targetChart_eq m m' d d' hP n π r r' hK z z') w).trans
      (targetChartEquivAt_apply m m' d d' hP n π r r' hK z' w).symm)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The target compact restriction of the transported library target fiber
identification is the target chart of the dynamic compact chart. -/
theorem targetCompactAt_comparisonAt (z : Fin (rationalImageRank m'.scheme) → Circle)
    (Y : ActualCommonLeviCoherence.fiber χg (conjugateRepresentation χ g (B (A₀))) K P₁
      (zg (1 * c (zs z)))) :
    parameterFiberCompactEquiv m' d' (conjugateBase hP K n π) z
        ((transportAt z) (targetFiberEquiv r r' d d' hP n (Az (zs z)).val.obj ((TrT (zs z) 1) Y))) =
      targetChartEquivAt m m' d d' hP n π r r' hK z ((ucT (1 * c (zs z))) Y) := by
  have hB := (unitaryOrbitParameterRepresentative m'.normCharacters (conjugateBase hP K n π)
    m'.unitaryCoordinates.toMulEquiv z).val.property.2
  have hi := (unitaryOrbitParameterRepresentative m'.normCharacters (conjugateBase hP K n π)
    m'.unitaryCoordinates.toMulEquiv z).val.property.1
  have h1 : targetChartEquivAt m m' d d' hP n π r r' hK z ((ucT (1 * c (zs z))) Y) =
      (pCR' z) (productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
        (targetParameterEquiv m m' d hP n π z)
        (targetFiberEquiv' m d d' hP n π r r' (zs z) ((TrT (zs z) 1) Y))) := by
    change (pCR' z) (productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
        (targetParameterEquiv m m' d hP n π z)
        (targetFiberEquiv' m d d' hP n π r r' (zs z)
          ((TrT (zs z) 1) ((ucT (1 * c (zs z))).symm ((ucT (1 * c (zs z))) Y))))) = _
    rw [LinearEquiv.symm_apply_apply]
  have h2 : targetFiberEquiv r r' d d' hP n (Az (zs z)).val.obj ((TrT (zs z) 1) Y) =
      targetFiberEquiv' m d d' hP n π r r' (zs z) ((TrT (zs z) 1) Y) :=
    DFunLike.congr_fun (targetFiberEquiv_eq m d d' hP n π r r' (zs z)) _
  have h3 := productInducedCoefficientTransport_eq_of_target (decomposition q) (isClosed_radical q)
    hB hi (conjugateParameterInducingEquiv m m' hP K n π z) (targetParameterEquiv m m' d hP n π z)
    (targetFiberEquiv' m d d' hP n π r r' (zs z) ((TrT (zs z) 1) Y))
  refine Eq.trans ?_ h1.symm
  refine Eq.trans (congrArg (fun X => parameterFiberCompactEquiv m' d' (conjugateBase hP K n π) z
    ((transportAt z) X)) h2) ?_
  exact congrArg (pCR' z) h3

set_option backward.isDefEq.respectTransparency.types false in
/-- The comparison of `targetCompactAt_comparisonAt`, with the chart read at the
target coordinate one. -/
theorem targetCompactAt_comparisonAt_one (z : Fin (rationalImageRank m'.scheme) → Circle)
    (Y : ActualCommonLeviCoherence.fiber χg (conjugateRepresentation χ g (B (A₀))) K P₁
      (zg (1 * c (zs z)))) :
    parameterFiberCompactEquiv m' d' (conjugateBase hP K n π) z
        ((transportAt z) (targetFiberEquiv r r' d d' hP n (Az (zs z)).val.obj ((TrT (zs z) 1) Y))) =
      targetChartEquivAt m m' d d' hP n π r r' hK 1 ((ucT (1 * c (zs z))) Y) :=
  (targetCompactAt_comparisonAt m m' d d' hP n π r r' hK z Y).trans
    (DFunLike.congr_fun (targetChartEquivAt_eq m m' d d' hP n π r r' hK z 1) _)

set_option backward.isDefEq.respectTransparency.types false in
/-- At every target torus coordinate, the target chart at coordinate one is
the composite of the inverse dynamic chart, the twist transport, the library
target fiber identification, the inducing transport and the target compact
restriction. -/
theorem targetChartEquivAt_one_eq_chain (z : Fin (rationalImageRank m'.scheme) → Circle) :
    ((ucT (1 * c (zs z))).symm.trans (TrT (zs z) 1).toLinearEquiv).trans
      ((targetFiberEquiv r r' d d' hP n (Az (zs z)).val.obj).toLinearEquiv.trans
        ((transportAt z).toLinearEquiv.trans
          (parameterFiberCompactEquiv m' d' (conjugateBase hP K n π) z))) =
      targetChartEquivAt m m' d d' hP n π r r' hK 1 :=
  LinearEquiv.ext fun w =>
    (targetCompactAt_comparisonAt_one m m' d d' hP n π r r' hK z
      ((ucT (1 * c (zs z))).symm w)).trans
      (congrArg (targetChartEquivAt m m' d d' hP n π r r' hK 1)
        (LinearEquiv.apply_symm_apply _ w))

/-! ### The target chart in the dynamic presentation of the ambient points -/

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

set_option backward.isDefEq.respectTransparency.types false in
/-- The target chart at the target coordinate one, on the dynamic compact
fiber of the conjugate base representative. -/
def targetChartEquivBase : WD₀ ≃ₗ[ℂ] Pic := by
  with_reducible_and_instances exact targetChartEquivAt m m' d d' hP n π r r' hK 1

/-- The target chart, a fixed identification of the dynamic compact fiber
of the conjugate inducing object with the target compact picture. -/
def targetChartEquiv : WD ≃ₗ[ℂ] Pic :=
  targetChartEquivBase m m' d d' hP n π r r' hK

set_option backward.isDefEq.respectTransparency.types false in
theorem targetChartEquiv_apply (w : WD₀) :
    targetChartEquiv m m' d d' hP n π r r' hK w =
      (by with_reducible_and_instances exact targetChartEquivAt m m' d d' hP n π r r' hK 1 w) :=
  rfl


end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
