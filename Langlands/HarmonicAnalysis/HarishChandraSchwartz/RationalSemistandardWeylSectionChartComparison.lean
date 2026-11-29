import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionCharts
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionSmoothness

/-! # Comparison of the intrinsic and dynamic compact charts -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open DynamicOppositeStandardIntertwining (normCharacters)

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2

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
local notation "χ" => r.hom
set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "c" => conjugateUnitaryCoordinates m m' hP K n
set_option hygiene false in
local notation "zS" => dynamicSourceParameter χ r.levi_eq m m' hP K n

/-- The shift of the base parameter in the twist relation is the dynamic
source point read from the target coordinate. -/
theorem dynamicParameter_eq_dynamicSourceParameter
    (z : Fin (rationalImageRank m'.scheme) → Circle) :
    dynamicParameter m r ((c).symm z) = zS z := by
  apply eq_dynamicSourceParameter χ r.levi_eq m m' hP K n z
  intro x
  let w := (c).symm z
  have hx : conjugationEquiv 1 (reverseLeviMembership r)
      (dynamicLeviPullback χ r.levi_eq x) = x := by
    apply Subtype.ext
    simp only [dynamicLeviPullback, conjugationEquiv_apply, inv_one, one_mul, mul_one]
  exact (dynamicParameter_apply m r w (dynamicLeviPullback χ r.levi_eq x)).trans
    (congrArg (m.unitaryCoordinates.symm w).val hx)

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
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso gD).hom)
set_option hygiene false in
local notation "B" => dynamicInducing r π.obj
set_option hygiene false in
local notation "Bg" => conjugateRepresentation χ gD B
set_option hygiene false in
local notation "P₀" => sourceParabolic r d
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK

variable
  (U : ActualComparison χ hG B K d.isCompact nK D (conjugateNormalization D gD) P₀ P₁)

/-- The base inducing object, read as an orbit representative, uses the
same certified comparison. -/
def certifiedBaseComparison :
    CertifiedRepresentativeComparison m d d' hP n π r r' hK D (baseRepresentative m π) :=
  U

/-- The chart value of the certified base representative agrees with the
compact comparison at the original normalization. -/
theorem baseCompactComparison_certifiedBase (s : unitaryUnramifiedCharacters (normCharacters χ))
    (x : ActualCommonLeviCoherence.fiber χ B K P₀ s) :
    baseCompactComparison d d' hP n π r r' hK D U s
        (unitaryChart χ hG B K d.isCompact P₀ s x) =
      unitaryChart χg hG Bg K d.isCompact P₁ (unitaryConjugateParameter χ gD s)
        (dynamicFamily m d d' hP n π r r' hK D (baseRepresentative m π)
          (certifiedBaseComparison m d d' hP n π r r' hK D U) s x) :=
  baseCompactComparison_chart d d' hP n π r r' hK D U s x

/-! ### The constant source chart -/

section SourceChart

open MeasureTheory Langlands.Induction TranslatedCoefficientValue

attribute [local instance]
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

set_option hygiene false in
local notation "Az" w:max => unitaryOrbitParameterRepresentative m.normCharacters π
  m.unitaryCoordinates.toMulEquiv w
set_option hygiene false in
local notation "cP" w:max => dynamicParameter m r w
set_option hygiene false in
local notation "TrS" w:max s:max =>
  representativeTransport χ hG K P₀ s (s * cP w) (sourceTwistEquiv m π r w s)
set_option hygiene false in
local notation "ucS" s:max =>
  unitaryChart χ hG (dynamicInducing r (baseRepresentative m π).val.obj) K d.isCompact P₀ s
set_option hygiene false in
local notation "pCR" w:max => parameterCompactRestriction (π := π) (decomposition p)
  (isClosed_radical p) m.unitaryCoordinates.toMulEquiv d.compact (isClosed_parabolic p)
  d.isCompact m.continuous_normCharacters d.projection_continuous d.factorization w

/-- The inverse of the source chart at the trivial torus parameter, read
through the inverses of its factors. -/
def sourceChartInv
    (y : ActualCommonLeviCompactTensor.compactFiber χ K (P₀).cocharacter (P₀).centralizer_eq
      (dynamicInducing r (baseRepresentative m π).val.obj)) :
    ProductInducedCompactPicture (decomposition p) K π.obj :=
  (pCR 1) ((sourceFiberEquiv r d (Az 1).val.obj) ((TrS 1 1).symm ((ucS (1 * cP 1)).symm y)))

theorem sourceChartInv_sourceChart (f : ProductInducedCompactPicture (decomposition p) K π.obj) :
    sourceChartInv m d π r (sourceChart m d π r 1 f) = f := by
  let e₁ := pCR 1
  let e₂ := sourceFiberEquiv r d (Az 1).val.obj
  let e₃ := TrS 1 1
  let e₄ := ucS (1 * cP 1)
  unfold sourceChartInv
  calc e₁ (e₂ (e₃.symm (e₄.symm (sourceChart m d π r 1 f))))
      = e₁ (e₂ (e₃.symm (e₄.symm (e₄ (e₃ (e₂.symm (e₁.symm f))))))) :=
        congrArg (fun y => e₁ (e₂ (e₃.symm (e₄.symm y)))) (sourceChart_apply m d π r 1 f)
    _ = e₁ (e₂ (e₃.symm (e₃ (e₂.symm (e₁.symm f))))) :=
        congrArg (fun y => e₁ (e₂ (e₃.symm y))) (e₄.symm_apply_apply _)
    _ = e₁ (e₂ (e₂.symm (e₁.symm f))) :=
        congrArg (fun y => e₁ (e₂ y)) (e₃.symm_apply_apply _)
    _ = e₁ (e₁.symm f) := congrArg e₁ (e₂.apply_symm_apply _)
    _ = f := e₁.apply_symm_apply f

theorem sourceChart_sourceChartInv
    (y : ActualCommonLeviCompactTensor.compactFiber χ K (P₀).cocharacter (P₀).centralizer_eq
      (dynamicInducing r (baseRepresentative m π).val.obj)) :
    sourceChart m d π r 1 (sourceChartInv m d π r y) = y := by
  let e₁ := pCR 1
  let e₂ := sourceFiberEquiv r d (Az 1).val.obj
  let e₃ := TrS 1 1
  let e₄ := ucS (1 * cP 1)
  calc sourceChart m d π r 1 (sourceChartInv m d π r y)
      = e₄ (e₃ (e₂.symm (e₁.symm (e₁ (e₂ (e₃.symm (e₄.symm y))))))) :=
        sourceChart_apply m d π r 1 _
    _ = e₄ (e₃ (e₂.symm (e₂ (e₃.symm (e₄.symm y))))) :=
        congrArg (fun x => e₄ (e₃ (e₂.symm x))) (e₁.symm_apply_apply _)
    _ = e₄ (e₃ (e₃.symm (e₄.symm y))) :=
        congrArg (fun x => e₄ (e₃ x)) (e₂.symm_apply_apply _)
    _ = e₄ (e₄.symm y) := congrArg e₄ (e₃.apply_symm_apply _)
    _ = y := e₄.apply_symm_apply y

/-- The source chart, which does not depend on the torus parameter, as a
linear equivalence onto the dynamic compact fiber of the base object, at
the trivial torus parameter. -/
def sourceChartEquiv :
    ProductInducedCompactPicture (decomposition p) K π.obj ≃ₗ[ℂ]
      ActualCommonLeviCompactTensor.compactFiber χ K (P₀).cocharacter (P₀).centralizer_eq
        (dynamicInducing r (baseRepresentative m π).val.obj) :=
  { sourceChart m d π r 1 with
    invFun := sourceChartInv m d π r
    left_inv := sourceChartInv_sourceChart m d π r
    right_inv := sourceChart_sourceChartInv m d π r }

/-- The linear equivalence is the source chart at the trivial torus parameter. -/
theorem sourceChartEquiv_apply (f : ProductInducedCompactPicture (decomposition p) K π.obj) :
    sourceChartEquiv m d π r f = sourceChart m d π r 1 f :=
  rfl

/-- On the fiber of a literal unitary twist, the source chart is the dynamic
compact chart of the base object at the shifted parameter, after the
identity-carrier transport of the twist. -/
theorem sourceChartEquiv_parameterFiber (w : Fin (rationalImageRank m.scheme) → Circle)
    (x : orbitFiber (Az w).val) :
    sourceChartEquiv m d π r (parameterFiberCompactEquiv m d π w x) =
      (ucS (1 * cP w)) ((TrS w 1) ((sourceFiberEquiv r d (Az w).val.obj).symm x)) := by
  refine ((sourceChartEquiv_apply m d π r _).trans (sourceChart_eq m d π r 1 w _)).trans
    ((sourceChart_apply m d π r w _).trans ?_)
  let e := parameterFiberCompactEquiv m d π w
  exact congrArg (fun y => (ucS (1 * cP w)) ((TrS w 1)
    ((sourceFiberEquiv r d (Az w).val.obj).symm y))) (e.symm_apply_apply x)

end SourceChart

section SourceComparison

set_option hygiene false in
local notation "Az" w:max => unitaryOrbitParameterRepresentative m.normCharacters π
  m.unitaryCoordinates.toMulEquiv w
set_option hygiene false in
local notation "cP" w:max => dynamicParameter m r w
set_option hygiene false in
local notation "TrS" w:max s:max =>
  representativeTransport χ hG K P₀ s (s * cP w) (sourceTwistEquiv m π r w s)

/-- The base comparison at the source parameter, applied in the source chart
of a literal parameter fiber, is the target dynamic chart of the base family
after the identity-carrier transport of the twist. -/
theorem baseCompactComparison_sourceChartEquiv
    (z : Fin (rationalImageRank m'.scheme) → Circle)
    (x : orbitFiber (Az ((c).symm z)).val) :
    baseCompactComparison d d' hP n π r r' hK D U (zS z)
        (sourceChartEquiv m d π r (parameterFiberCompactEquiv m d π ((c).symm z) x)) =
      unitaryChart χg hG Bg K d.isCompact P₁ (unitaryConjugateParameter χ gD (1 * cP ((c).symm z)))
        (dynamicFamily m d d' hP n π r r' hK D (baseRepresentative m π)
          (certifiedBaseComparison m d d' hP n π r r' hK D U) (1 * cP ((c).symm z))
          ((TrS ((c).symm z) 1) ((sourceFiberEquiv r d (Az ((c).symm z)).val.obj).symm x))) := by
  have hs : 1 * cP ((c).symm z) = zS z :=
    (one_mul _).trans (dynamicParameter_eq_dynamicSourceParameter m m' d hP n r z)
  refine (congrArg (fun s => baseCompactComparison d d' hP n π r r' hK D U s
    (sourceChartEquiv m d π r (parameterFiberCompactEquiv m d π ((c).symm z) x))) hs.symm).trans ?_
  refine (congrArg (baseCompactComparison d d' hP n π r r' hK D U (1 * cP ((c).symm z)))
    (sourceChartEquiv_parameterFiber m d π r ((c).symm z) x)).trans ?_
  exact baseCompactComparison_certifiedBase m d d' hP n π r r' hK D U _ _

end SourceComparison

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
