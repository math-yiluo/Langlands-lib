import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakComparisonComposition
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTargetChart

/-! # The compact chart of the compared opposite value -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison
open ActualCommonLeviCoherence
open ActualCommonLeviV3 (UnitaryComparisonFamily)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open ActualParabolicTranslation (conjugatePresentation)
open ActualParabolicUnitaryTranslation (ofCommonLevi unitaryTranslation)
open ActualConjugateLeviCoherence (LeviNormalization)

open private oppositeIndex oppositeLift oppositeParabolic comparedOppositeValue
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (A : Representatives a ha mu t)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "K" => (d t.1).compact
set_option hygiene false in
local notation "hK" => (d t.1).isCompact
set_option hygiene false in
local notation "hP" => C.centralizer_le t.1
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "g" => (nK : rationalPoints G)
set_option hygiene false in
local notation "χ" => (r).hom
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter χ g 1
set_option hygiene false in
local notation "B" => WeylComparison.dynamicInducing r A.val.obj
set_option hygiene false in
local notation "Bg" => conjugateRepresentation χ g B
set_option hygiene false in
local notation "π" => base a ha mu t
set_option hygiene false in
local notation "Dg" => conjugateNormalization
  (representativeNormalization (chosenLeviModel t.1) r π (C.normalization t) A) g
set_option hygiene false in
local notation "hKK" => RationalDynamicSource.conjugateCompact_eq_self g K (nK).property
set_option hygiene false in
local notation "P₀" => WeylComparison.sourceParabolic r (d t.1)
set_option hygiene false in
local notation "Pg" => conjugatePresentation χ g K K hKK P₀
set_option hygiene false in
local notation "P'" => WeylComparison.targetParabolic r r' (d t.1) (d q) hP n (C.sameCompact t.1 q)
set_option hygiene false in
local notation "Pbar" => oppositeParabolic C n
set_option hygiene false in
local notation "E" => WeylComparison.targetFiberEquiv r r' (d t.1) (d q) hP n A.val.obj
set_option hygiene false in
local notation "F₀" => WeylComparison.sourceFiberEquiv r (d t.1) A.val.obj

set_option hygiene false in
local notation "qbar" => oppositeIndex (C.presentation q)
set_option hygiene false in
local notation "nbar" => oppositeLift C n
set_option hygiene false in
local notation "BgOf" A:max => conjugateRepresentation χ g (WeylComparison.dynamicInducing r (A).val.obj)

set_option hygiene false in
local notation "rbar" => C.presentation qbar
set_option hygiene false in
local notation "gb" => (compactPoint hP K nbar : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χgb" => (χ ≫ (G.innerIso gb).hom)
set_option hygiene false in
local notation "zgb" => unitaryConjugateParameter χ gb
set_option hygiene false in
local notation "pUgb" => ActualCommonLeviV3.unitaryParameter χgb
set_option hygiene false in
local notation "DynGb" A:max => conjugateRepresentation χ gb (WeylComparison.dynamicInducing r (A).val.obj)
set_option hygiene false in
local notation "TwGb" A:max z:max => ActualCommonLeviTensor.twistObject χgb (pUgb z) (DynGb A)
set_option hygiene false in
local notation "Az" z:max => unitaryOrbitParameterRepresentative (chosenLeviModel t.1).normCharacters π
  (chosenLeviModel t.1).unitaryCoordinates.toMulEquiv z
set_option hygiene false in
local notation "zsb" z:max =>
  (conjugateUnitaryCoordinates (chosenLeviModel t.1) (chosenLeviModel qbar) hP K nbar).symm z
set_option hygiene false in
local notation "Tbar" => C.fiberComparison t qbar nbar

set_option hygiene false in
local notation "P₁b" => WeylComparison.targetParabolic r rbar (d t.1) (d qbar) hP nbar
  (C.sameCompact t.1 qbar)


set_option maxHeartbeats 3200000 in
/-- **The compact chart of the compared opposite value.** Let `A` be isomorphic to the literal
twist `Az (zsb z)` of the target coordinate `z` of the opposite comparison, and let `Etw` identify
the trivial twists of their conjugated inducing objects. The compact chart, at the opposite
parabolic, of the compared opposite value of a section `v` at `A` is the chart base change
along the target twist transport followed by `Etw` and the removal of the trivial twist, applied
to the base target chart of the target compact picture of the opposite comparison of `v` at the
literal twist. -/
theorem unitaryChart_comparedOppositeValue
    {A : UnitaryOrbitRepresentative (chosenLeviModel t.1).normCharacters π}
    (v : smoothOrbitSections (chosenLeviModel t.1) (d t.1) π)
    (z : Fin (rationalImageRank (chosenLeviModel qbar).scheme) → Circle)
    (e : (Az (zsb z)).val.obj.representation.Equiv A.val.obj.representation)
    (Etw : (TwGb (Az (zsb z)) (zgb 1)).representation.Equiv (TwGb A (zgb 1)).representation)
    (hone : (DynamicOppositeStandardIntertwining.parameterTransport χgb
      (pUgb (zgb 1))).val.toMonoidHom = 1) :
    ActualConjugateLeviCoherence.unitaryChart χgb hG (DynGb A) K hK P₁b (zgb 1)
        (comparedOppositeValue C n A v) =
      ActualCommonLeviCompactTensor.chartBaseChange χgb K hK (P₁b).cocharacter
        (P₁b).centralizer_eq _
        (((targetTwistEquiv (chosenLeviModel t.1) (d t.1) hP nbar π r (zsb z) 1).trans Etw).trans
          (ActualCommonLeviCompactTensor.trivialTwistEquiv χgb (DynGb A) (pUgb (zgb 1)) hone))
        ((targetChartEquivAt (chosenLeviModel t.1) (chosenLeviModel qbar) (d t.1) (d qbar) hP nbar
            π r rbar (C.sameCompact t.1 qbar) 1).symm
          ((parameterFiberCompactEquiv (chosenLeviModel qbar) (d qbar) (conjugateBase hP K nbar π) z)
            ((productInducedCoefficientTransport (decomposition qbar) (isClosed_radical qbar)
              (conjugateParameterInducingEquiv (chosenLeviModel t.1) (chosenLeviModel qbar) hP K
                nbar π z))
              (Tbar (Az (zsb z)) (v.val (Az (zsb z))))))) := by
  have hval : @Eq (ActualCommonLeviTensor.coefficientFiber χgb (P₁b).cocharacter
      (P₁b).centralizer_eq (DynGb A) (pUgb (zgb 1))) (comparedOppositeValue C n A v)
      ((WeylComparison.targetFiberEquiv r rbar (d t.1) (d qbar) hP nbar A.val.obj).symm
        (Tbar A (v.val A))) := by
    dsimp only [comparedOppositeValue]
  have h := unitaryChart_targetValue (chosenLeviModel t.1) (chosenLeviModel qbar) (d t.1)
    (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar) Tbar
    (C.fiberComparison_natural t qbar nbar) v z e Etw hone
  exact (congrArg (ActualConjugateLeviCoherence.unitaryChart χgb hG (DynGb A) K hK P₁b (zgb 1))
    hval).trans h

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
