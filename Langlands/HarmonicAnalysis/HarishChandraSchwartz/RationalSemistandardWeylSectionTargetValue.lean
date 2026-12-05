import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionRealization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTargetDynamic
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionSmoothness
import Langlands.Representation.Plancherel.ActualCommonLeviCompactTensorBaseChange

/-! # Dynamic target charts of the actual Weyl comparison at literal twists -/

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

open private baseCompactComparison_finiteSmoothFamilies_iff
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionSmoothness

variable
  (U : ActualComparison χ hG B K d.isCompact nK D (conjugateNormalization D gD) P₀ P₁)

set_option maxHeartbeats 4000000 in
/-- **Finite smoothness of the dynamic target charts.** For a smooth orbit section `v`, the
base compact comparison at `zS z`, applied in the constant source chart to the compact
restriction of `v` at the source parameter `(c).symm z`, is a finite smooth family in the
target coordinate `z`. -/
theorem finiteSmooth_baseCompactComparison (v : smoothOrbitSections m d π) :
    (fun z => baseCompactComparison d d' hP n π r r' hK D U (zS z)
        (sourceChartEquiv m d π r
          (parameterFiberCompactEquiv m d π ((c).symm z) (v.val (Az ((c).symm z)))))) ∈
      finiteSmoothFamilies _ W := by
  let R := orbitCompactRestriction m d π v.val
  have hR : R ∈ finiteSmoothFamilies _ _ := v.property.2
  have hQ := (mem_finiteSmoothFamilies_conjugateUnitaryCoordinates_iff m m' hP K n R).mpr hR
  have hS := (mem_finiteSmoothFamilies_linearEquiv_iff (R ∘ (c).symm)
    (sourceChartEquiv m d π r)).mpr hQ
  exact (baseCompactComparison_finiteSmoothFamilies_iff m m' d d' hP n π r r' hK D U
    (fun z => sourceChartEquiv m d π r ((R ∘ (c).symm) z))).mpr hS

set_option hygiene false in
local notation "Pic" => ProductInducedCompactPicture (decomposition q) d'.compact
  (conjugateBase hP K n π).obj

set_option maxHeartbeats 4000000 in
/-- **The target compact picture of an actual comparison at a literal twist.** For an actual
comparison family `T` and a vector `x` of the literal fiber of the source parameter
`(c).symm z`, the target compact picture of `T x` is the target chart of the base compact
comparison at `zS z`, applied in the constant source chart. -/
theorem targetCompact_actualFamily (T : ComparisonFamily m d hP n π)
    (hT : IsActualFamily m d d' hP n π r r' hK D T)
    (z : Fin (rationalImageRank m'.scheme) → Circle) (x : orbitFiber (Az ((c).symm z)).val) :
    (targetCompactAt z) ((transportAt z) (T (Az ((c).symm z)) x)) =
      targetChartEquiv m m' d d' hP n π r r' hK
        (baseCompactComparison d d' hP n π r r' hK D U (zS z)
          (sourceChartEquiv m d π r (parameterFiberCompactEquiv m d π ((c).symm z) x))) := by
  have hW := targetCompactAt_comparison m m' d d' hP n π r r' hK
  have hF := actualFamily_compactFibers m m' d d' hP n π r r' hK D U
    (targetChartEquiv m m' d d' hP n π r r' hK) T hT hW z x
  exact ((targetChartEquiv m m' d d' hP n π r r' hK).apply_symm_apply _).symm.trans
    (congrArg (targetChartEquiv m m' d d' hP n π r r' hK) hF)

include U in
set_option maxHeartbeats 4000000 in
/-- **Finite smoothness of the target compact pictures.** For an actual comparison family `T`
and a smooth orbit section `v`, the target compact picture of `T` applied to the value of `v`
at the literal twist of the source parameter `(c).symm z` is a finite smooth family in the
target coordinate `z`. -/
theorem finiteSmooth_targetCompact (T : ComparisonFamily m d hP n π)
    (hT : IsActualFamily m d d' hP n π r r' hK D T) (v : smoothOrbitSections m d π) :
    (fun z => (targetCompactAt z) ((transportAt z)
      (T (Az ((c).symm z)) (v.val (Az ((c).symm z)))))) ∈ finiteSmoothFamilies _ Pic := by
  have h := mem_finiteSmoothFamilies_linearMap
    (finiteSmooth_baseCompactComparison m m' d d' hP n π r r' hK D U v)
    (targetChartEquiv m m' d d' hP n π r r' hK).toLinearMap
  have hfun : (fun z => (targetCompactAt z) ((transportAt z)
      (T (Az ((c).symm z)) (v.val (Az ((c).symm z)))))) =
      fun z => (targetChartEquiv m m' d d' hP n π r r' hK).toLinearMap
        (baseCompactComparison d d' hP n π r r' hK D U (zS z)
          (sourceChartEquiv m d π r
            (parameterFiberCompactEquiv m d π ((c).symm z) (v.val (Az ((c).symm z)))))) :=
    funext fun z => targetCompact_actualFamily m m' d d' hP n π r r' hK D U T hT z
      (v.val (Az ((c).symm z)))
  rw [hfun]
  exact h

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
