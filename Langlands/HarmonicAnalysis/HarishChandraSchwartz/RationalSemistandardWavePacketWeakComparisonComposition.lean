import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionActual
import Langlands.Representation.Plancherel.ActualCommonLeviCoherenceProof

/-! # Composition of the normalized comparisons through the opposite parabolic -/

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

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  LeviNormalization.normal LeviNormalization.quotientMeasurable LeviNormalization.quotientBorel
  LeviNormalization.quotientHaar LeviNormalization.quotientInversion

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

private def translatedAtOne (k : K) (y : orbitFiber A.val) :
    fiber (χ ≫ (G.innerIso (k : rationalPoints G)).hom)
      (conjugateRepresentation χ (k : rationalPoints G) B) K
      (conjugatePresentation χ (k : rationalPoints G) K K
        (RationalDynamicSource.conjugateCompact_eq_self (k : rationalPoints G) K k.property) P₀)
      (unitaryConjugateParameter χ (k : rationalPoints G) 1) :=
  unitaryTranslation χ (k : rationalPoints G) B K K
    (RationalDynamicSource.conjugateCompact_eq_self (k : rationalPoints G) K k.property)
    P₀ hG hK hK 1 ((F₀).symm y)

private theorem exists_targetComparisonAtOne :
    ∃ U : UnitaryComparisonFamily χg Bg (Pg).cocharacter (Pg).centralizer_eq
        (P').cocharacter (P').centralizer_eq,
      IsActualNormalizedComparison χg hG Bg (Dg).center (Dg).central (Dg).quotientMeasure
        (Dg).squareIntegrable (Dg).irreducible K hK Pg P' U ∧
      ∀ y : orbitFiber A.val,
        (E).symm (C.fiberComparison t q n A y) = U zg (translatedAtOne C A nK y) := by
  obtain ⟨U, hU⟩ := actualFamily_certified (chosenLeviModel t.1) (d t.1) (d q) hP n
    π r r' (C.sameCompact t.1 q) (C.normalization t) A _ (C.fiberComparison_isActual t q n)
  obtain ⟨_, _, V, hV, hUV, _⟩ := U.property
  refine ⟨V, hV, fun y => ?_⟩
  let family : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ g B K K P₀ P' :=
    certifiedUnitaryFamily (chosenLeviModel t.1) (d t.1) (d q) hP n
    π r r' (C.sameCompact t.1 q) (C.normalization t) A U
  let family' : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ g B K K P₀ P' :=
    ofCommonLevi χ g B K K hKK P₀ hG hK hK P' V
  have hFamily : family = family' := by
    unfold family family' certifiedUnitaryFamily
    with_reducible_and_instances exact eq_of_heq hUV
  have hMap : C.fiberComparison t q n A =
      WeylComparison.comparisonAtOne r r' (d t.1) (d q) hP n (C.sameCompact t.1 q)
        A.val.obj family := eq_of_heq hU
  have hPoint : C.fiberComparison t q n A y = E (family 1 ((F₀).symm y)) := by
    exact congrArg (fun L => L y) hMap
  let eval (L : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ g B K K P₀ P') :
      fiber χg Bg K P' zg := L 1 ((F₀).symm y)
  have hEval : family 1 ((F₀).symm y) = family' 1 ((F₀).symm y) :=
    congrArg eval hFamily
  have hTranslated : family' 1 ((F₀).symm y) = V zg (translatedAtOne C A nK y) := by
    have h := ActualConjugateLeviCoherence.ofCommonLevi_apply
      χ hG B K hK nK P₀ P' V 1 ((F₀).symm y)
    dsimp only [family', translatedAtOne]
    with_reducible_and_instances exact h
  have hCancel := (E).symm_apply_apply (family 1 ((F₀).symm y))
  exact (congrArg (E).symm hPoint).trans (hCancel.trans (hEval.trans hTranslated))

set_option maxHeartbeats 6400000 in
/-- The two semistandard Weyl comparisons are joined by a single actual
normalized comparison from the opposite parabolic to the target. -/
theorem exists_normalizedOppositeToTarget :
    ∃ (D : LeviNormalization χg Bg)
      (V : UnitaryComparisonFamily χg Bg (Pbar).cocharacter (Pbar).centralizer_eq
        (P').cocharacter (P').centralizer_eq),
      IsActualNormalizedComparison χg hG Bg D.center D.central D.quotientMeasure
        D.squareIntegrable D.irreducible K hK Pbar P' V ∧
      ∀ v : Sections t,
        V zg (comparedOppositeValue C n A v) = (E).symm (C.fiberComparison t q n A (v.val A)) := by
  obtain ⟨U, hU, hAt⟩ := exists_targetComparisonAtOne C n A
  obtain ⟨Ubar, hUbar, hAtBar⟩ := exists_targetComparisonAtOne C
    (q := oppositeIndex r') (oppositeLift C n) A
  obtain ⟨⟨system, hSystem, _, hComp, _⟩, hUnique⟩ :=
    closedCommonLeviCoherence χg hG Bg (Dg).center (Dg).central (Dg).quotientMeasure
      (Dg).squareIntegrable (Dg).irreducible K hK (Dg).splitCenter
  have hBar : Ubar = system Pg Pbar :=
    hUnique Pg Pbar Ubar (system Pg Pbar) hUbar (hSystem Pg Pbar)
  have hTarget : U = system Pg P' :=
    hUnique Pg P' U (system Pg P') hU (hSystem Pg P')
  refine ⟨Dg, system Pbar P', hSystem Pbar P', fun v => ?_⟩
  have hRight := hAt (v.val A)
  let x : fiber χg Bg K Pg zg := translatedAtOne C A nK (v.val A)
  let kBar : K := compactPoint hP K (oppositeLift C n)
  have hSource : translatedAtOne C A kBar (v.val A) = x := by
    dsimp only [x, kBar, compactPoint, oppositeLift]
  have hLeft : comparedOppositeValue C n A v = Ubar zg x := by
    let qbar := oppositeIndex r'
    let nbar := oppositeLift C n
    let Ebar := WeylComparison.targetFiberEquiv r (C.presentation qbar) (d t.1) (d qbar)
      hP nbar A.val.obj
    have hValue : comparedOppositeValue C n A v =
        Ebar.symm (C.fiberComparison t qbar nbar A (v.val A)) := by
      dsimp only [comparedOppositeValue, qbar, nbar, Ebar]
    have hRead : Ebar.symm (C.fiberComparison t qbar nbar A (v.val A)) =
        Ubar (unitaryConjugateParameter χ (kBar : rationalPoints G) 1)
          (translatedAtOne C A kBar (v.val A)) := by
      unfold Ebar qbar nbar kBar
      with_reducible_and_instances exact hAtBar (v.val A)
    exact hValue.trans (hRead.trans (congrArg (Ubar zg) hSource))
  have h₀ : Ubar zg x = system Pg Pbar zg x :=
    congrArg (fun L : UnitaryComparisonFamily χg Bg (Pg).cocharacter (Pg).centralizer_eq
      (Pbar).cocharacter (Pbar).centralizer_eq => L zg x) hBar
  have h₁ : U zg x = system Pg P' zg x :=
    congrArg (fun L : UnitaryComparisonFamily χg Bg (Pg).cocharacter (Pg).centralizer_eq
      (P').cocharacter (P').centralizer_eq => L zg x) hTarget
  exact (congrArg (system Pbar P' zg) (hLeft.trans h₀)).trans
    ((hComp Pg Pbar P' zg x).trans (h₁.symm.trans hRight.symm))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
