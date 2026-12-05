import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTargetValue
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionNaturality

/-! # Compact charts of the target values of an actual comparison at any representative -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence TranslatedCoefficientValue

open private targetFiberEquiv_transport
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionNaturality

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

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
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "B" A:max => dynamicInducing r (A).val.obj
set_option hygiene false in
local notation "DynG" A:max => conjugateRepresentation χ g (B A)
set_option hygiene false in
local notation "zg" => ActualConjugateLeviV3.unitaryConjugateParameter χ g
set_option hygiene false in
local notation "pUg" => ActualCommonLeviV3.unitaryParameter χg
set_option hygiene false in
local notation "TwG" A:max z:max => ActualCommonLeviTensor.twistObject χg (pUg z) (DynG A)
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
local notation "tFE" A:max => targetFiberEquiv r r' d d' hP n (A).val.obj
set_option hygiene false in
local notation "targetCompactAt" z:max => parameterFiberCompactEquiv m' d' (conjugateBase hP K n π) z
set_option hygiene false in
local notation "transportAt" z:max =>
  productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
    (conjugateParameterInducingEquiv m m' hP K n π z)

/-- **Transport of target values between representatives.** Let `T` be a comparison family
with inducing naturality and `v` a smooth orbit section. For an isomorphism `e` of two
representatives of the orbit and any identification `E` of the trivial twists of their
conjugated inducing objects, the target value of `v` at the second representative is the
representative transport along `E` of its target value at the first. -/
theorem targetValue_transport (T : ComparisonFamily m d hP n π)
    (hN : InducingNaturality m d hP n π T) (v : smoothOrbitSections m d π) {A₁ A₂ : Ω}
    (e : A₁.val.obj.representation.Equiv A₂.val.obj.representation)
    (E : (TwG A₁ (zg 1)).representation.Equiv (TwG A₂ (zg 1)).representation) :
    (tFE A₂).symm (T A₂ (v.val A₂)) =
      representativeTransport χg hG K P₁ (zg 1) (zg 1) E ((tFE A₁).symm (T A₁ (v.val A₁))) := by
  have h1 := targetFiberEquiv_transport m d d' hP n π r r' hK
    (conjugateInducingEquiv m d hP n π e) E ((tFE A₁).symm (T A₁ (v.val A₁)))
  have h2 : (tFE A₁) ((tFE A₁).symm (T A₁ (v.val A₁))) = T A₁ (v.val A₁) :=
    Representation.Equiv.apply_symm_apply _ _
  have h3 := hN A₁ A₂ e (v.val A₁)
  have h4 : v.val A₂ = productInducedCoefficientTransport (decomposition p)
      (isClosed_radical p) e (v.val A₁) := v.property.1 A₁ A₂ e
  have key : (tFE A₂) (representativeTransport χg hG K P₁ (zg 1) (zg 1) E
      ((tFE A₁).symm (T A₁ (v.val A₁)))) = T A₂ (v.val A₂) :=
    h1.trans ((congrArg (productInducedCoefficientTransport (decomposition q)
      (isClosed_radical q) (conjugateInducingEquiv m d hP n π e)) h2).trans
      (h3.symm.trans (congrArg (T A₂) h4.symm)))
  exact (congrArg (tFE A₂).symm key.symm).trans (Representation.Equiv.symm_apply_apply _ _)

/-- **The compact chart of the target value at any representative.** Let `T` be a comparison
family with inducing naturality and `v` a smooth orbit section. Let `A` be a representative
isomorphic to the literal twist `Az ((zs z))` of the target coordinate `z`, and let `E` identify
the trivial twists of their conjugated inducing objects. The compact chart of the target value
of `v` at `A` is the chart base change along the target twist transport followed by `E` and
the removal of the trivial twist, applied to the base target chart of the target compact
picture of `T` at the literal twist. -/
theorem unitaryChart_targetValue (T : ComparisonFamily m d hP n π)
    (hN : InducingNaturality m d hP n π T) (v : smoothOrbitSections m d π)
    (z : Fin (rationalImageRank m'.scheme) → Circle) {A : Ω}
    (e : (Az (zs z)).val.obj.representation.Equiv A.val.obj.representation)
    (E : (TwG (Az (zs z)) (zg 1)).representation.Equiv (TwG A (zg 1)).representation)
    (hone : (DynamicOppositeStandardIntertwining.parameterTransport χg
      (pUg (zg 1))).val.toMonoidHom = 1) :
    unitaryChart χg hG (DynG A) K d.isCompact P₁ (zg 1) ((tFE A).symm (T A (v.val A))) =
      ActualCommonLeviCompactTensor.chartBaseChange χg K d.isCompact (P₁).cocharacter
        (P₁).centralizer_eq _
        (((Tz (zs z) 1).trans E).trans
          (ActualCommonLeviCompactTensor.trivialTwistEquiv χg (DynG A) (pUg (zg 1)) hone))
        ((targetChartEquivAt m m' d d' hP n π r r' hK 1).symm
          ((targetCompactAt z) ((transportAt z) (T (Az (zs z)) (v.val (Az (zs z))))))) := by
  have h1 := targetValue_transport m d d' hP n π r r' hK T hN v e E
  have h2 := (Representation.Equiv.apply_symm_apply (TrT (zs z) 1)
    ((tFE (Az (zs z))).symm (T (Az (zs z)) (v.val (Az (zs z)))))).symm
  have h3 := ActualCommonLeviCompactTensor.representativeTransport_trans χg hG K P₁
    (zg (1 * c (zs z))) (zg 1) (zg 1) (Tz (zs z) 1) E
    ((TrT (zs z) 1).symm ((tFE (Az (zs z))).symm (T (Az (zs z)) (v.val (Az (zs z))))))
  have h4 := ActualCommonLeviCompactTensor.unitaryChart_representativeTransport χg hG K
    d.isCompact P₁ (zg (1 * c (zs z))) (zg 1) ((Tz (zs z) 1).trans E) hone
    ((TrT (zs z) 1).symm ((tFE (Az (zs z))).symm (T (Az (zs z)) (v.val (Az (zs z))))))
  have hchain := DFunLike.congr_fun (targetChartEquivAt_one_eq_chain m m' d d' hP n π r r' hK z)
    ((ucT (1 * c (zs z))) ((TrT (zs z) 1).symm
      ((tFE (Az (zs z))).symm (T (Az (zs z)) (v.val (Az (zs z)))))))
  have h6 : (tFE (Az (zs z))) ((TrT (zs z) 1) ((TrT (zs z) 1).symm
      ((tFE (Az (zs z))).symm (T (Az (zs z)) (v.val (Az (zs z))))))) =
      T (Az (zs z)) (v.val (Az (zs z))) :=
    (congrArg (tFE (Az (zs z))) h2.symm).trans (Representation.Equiv.apply_symm_apply _ _)
  have h5 : (ucT (1 * c (zs z))) ((TrT (zs z) 1).symm
      ((tFE (Az (zs z))).symm (T (Az (zs z)) (v.val (Az (zs z)))))) =
      (targetChartEquivAt m m' d d' hP n π r r' hK 1).symm
        ((targetCompactAt z) ((transportAt z) (T (Az (zs z)) (v.val (Az (zs z)))))) := by
    refine ((targetChartEquivAt m m' d d' hP n π r r' hK 1).symm_apply_apply _).symm.trans ?_
    refine congrArg (targetChartEquivAt m m' d d' hP n π r r' hK 1).symm ?_
    refine hchain.symm.trans ?_
    refine congrArg (fun y => (targetCompactAt z) ((transportAt z) y)) ?_
    refine (congrArg (fun y => (tFE (Az (zs z))) ((TrT (zs z) 1) y))
      ((ucT (1 * c (zs z))).symm_apply_apply _)).trans h6
  exact (congrArg (unitaryChart χg hG (DynG A) K d.isCompact P₁ (zg 1)) h1).trans
    ((congrArg (fun y => unitaryChart χg hG (DynG A) K d.isCompact P₁ (zg 1)
      (representativeTransport χg hG K P₁ (zg 1) (zg 1) E y)) h2).trans
      ((congrArg (unitaryChart χg hG (DynG A) K d.isCompact P₁ (zg 1)) h3).trans
        (h4.trans (congrArg (ActualCommonLeviCompactTensor.chartBaseChange χg K d.isCompact
          (P₁).cocharacter (P₁).centralizer_eq _
          (((Tz (zs z) 1).trans E).trans
            (ActualCommonLeviCompactTensor.trivialTwistEquiv χg (DynG A) (pUg (zg 1)) hone)))
          h5))))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
