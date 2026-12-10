import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.NormalizedIntertwining.Archimedean.CharacterPairBoundaryPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCharacterSegmentSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceProof

/-!
# Normalized swap of character segment quotients

The low boundary presentation for the standard two-block parabolic gives a
normalized presentation regular at unseparated endpoints of character segments.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal (realSelfDualMeasure complexSelfDualMeasure)
open Langlands.LocalFactor.Archimedean

private theorem segmentRank_eq (k : Fin 2 → ℕ) :
    (∑ i, (k i + 1) * ((0 : ℕ) + 1)) = k 0 + k 1 + 2 := by
  simp only [Nat.zero_add, Nat.mul_one, Fin.sum_univ_two]
  omega

private theorem segmentShape_eq (k : Fin 2 → ℕ) :
    (blockShape (k 0) (k 1)).rankCast (segmentRank_eq k).symm =
      segmentBlockShape (fun _ => 0) k := by
  refine BlockShape.ext_of_size (B₁ := (blockShape (k 0) (k 1)).rankCast (segmentRank_eq k).symm)
    (B₂ := segmentBlockShape (fun _ => 0) k) rfl ?_
  intro i
  change ![k 0 + 1, k 1 + 1] i = (k i + 1) * 1
  rw [Nat.mul_one]
  fin_cases i <;> rfl

private def BoundaryPresentationOn {K : Type} [RCLike K] [MeasurableSpace K]
    {N : ℕ} (B : BlockShape N) (hB : B.length = 2) (r t : ℕ)
    (p q : Kˣ →* ℂˣ) (D : ℂ → ℂ) : Prop :=
  let i := Fin.cast hB.symm (0 : Fin 2)
  let j := Fin.cast hB.symm (1 : Fin 2)
  let σ := Equiv.swap i j
  ∀ (π : Blocks K B),
    (∀ l (v : (π l).KFinite) g, v.val g =
      ((if l = i then p else q) (determinant g) : ℂ) * v.val 1) →
    ∀ (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure]
      (U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)),
      IsUnnormalizedPresentation μ σ π U →
      (∀ l, IsAdmissibleGKModule ((permutedBlocks σ π) l).gkRep) →
      ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
        IsUnnormalizedPresentation μ σ π P ∧
          P.den = fun s => segmentPairRegularizer D r t (s i - s j)

private theorem boundaryPresentationOn_rankCast {K : Type} [RCLike K] [MeasurableSpace K]
    {M N : ℕ} {C : BlockShape M} {B : BlockShape N} {hC : C.length = 2} {hB : B.length = 2}
    {r t : ℕ} {p q : Kˣ →* ℂˣ} {D : ℂ → ℂ} (e : M = N) (hb : C.rankCast e = B)
    (h : BoundaryPresentationOn C hC r t p q D) : BoundaryPresentationOn B hB r t p q D := by
  subst N
  subst B
  exact h

private theorem boundaryPresentationOn_segment {K : Type} [RCLike K] [MeasurableSpace K]
    (k : Fin 2 → ℕ) {p q : Kˣ →* ℂˣ} {D : ℂ → ℂ}
    (h : CharacterPairBoundaryPresentationFor (k 0) (k 1) p q D) :
    BoundaryPresentationOn (segmentBlockShape (fun _ => 0) k) rfl (k 0) (k 1) p q D := by
  have h' : BoundaryPresentationOn (blockShape (k 0) (k 1)) rfl (k 0) (k 1) p q D := h
  exact boundaryPresentationOn_rankCast (segmentRank_eq k).symm (segmentShape_eq k) h'

/-- The normalized swap of two centered character segments is regular at
unseparated endpoints if their quotient blocks have determinant covariance. -/
def CharacterSegmentBoundaryPresentationStatement : Prop :=
  (∀ (k : Fin 2 → ℕ) (η : Fin 2 → Block ℝ 1) (p : Fin 2 → RealCharacterData)
      (J : Blocks ℝ (segmentBlockShape (fun _ => 0) k)) (a : ℝˣ) (x : Fin 2 → ℂ),
    (∀ i, (η i).IsIrreducibleAdmissible) →
    (∀ i, IsRealLanglandsParameter (η i) [.character (p i)]) →
    (∀ i, IsRealUnitaryDiscreteBlock (.character (p i))) →
    (∀ i, IsSegmentQuotient (J i) (η i) (k i) Nat.one_pos rfl (-(k i : ℝ) / 2)) →
    (∀ i (v : (J i).KFinite) g, v.val g = ((p i).character (determinant g) : ℂ) * v.val 1) →
    (¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)) →
    IsNormalizedHolomorphicAt realParameterSystem a swapBlocks J x) ∧
  (∀ (k : Fin 2 → ℕ) (η : Fin 2 → Block ℂ 1) (p : Fin 2 → ComplexCharacterData)
      (J : Blocks ℂ (segmentBlockShape (fun _ => 0) k)) (a : ℂˣ) (x : Fin 2 → ℂ),
    (∀ i, (η i).IsIrreducibleAdmissible) →
    (∀ i, IsComplexLanglandsParameter (η i) [p i]) →
    (∀ i, (p i).exponent.re = 0) →
    (∀ i, IsSegmentQuotient (J i) (η i) (k i) Nat.one_pos rfl (-(k i : ℝ) / 2)) →
    (∀ i (v : (J i).KFinite) g, v.val g = ((p i).character (determinant g) : ℂ) * v.val 1) →
    (¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)) →
    IsNormalizedHolomorphicAt complexParameterSystem a swapBlocks J x)

private theorem segmentBoundary_of_twoBlocks {K : Type} [RCLike K] [MeasurableSpace K]
    (k : Fin 2 → ℕ) (p : Fin 2 → Kˣ →* ℂˣ) (D : ℂ → ℂ)
    (J : Blocks K (segmentBlockShape (fun _ => 0) k)) (μ : AdditiveHaarMeasure K)
    [SigmaFinite μ.measure] (hex : UnnormalizedPresentationExistenceFor K)
    (hJ : ∀ i, (J i).IsIrreducibleAdmissible)
    (hχ : ∀ i (v : (J i).KFinite) g, v.val g = (p i (determinant g) : ℂ) * v.val 1)
    (h : CharacterPairBoundaryPresentationFor (k 0) (k 1) (p 0) (p 1) D) :
    ∃ P : MeromorphicFamily J (permutedBlocks swapBlocks J) id (permutedParameter swapBlocks),
      IsUnnormalizedPresentation μ swapBlocks J P ∧
        P.den = fun s => segmentPairRegularizer D (k 0) (k 1) (s (0 : Fin 2) - s (1 : Fin 2)) := by
  obtain ⟨U, hU⟩ := hex μ _ _ J hJ swapBlocks
  have h' := boundaryPresentationOn_segment k h
  exact h' J (by intro i; fin_cases i <;> simpa using hχ _) μ U hU
    (fun i => (hJ (swapBlocks.symm i)).2)

set_option maxHeartbeats 850000 in
theorem characterSegmentBoundaryPresentation : CharacterSegmentBoundaryPresentationStatement := by
  constructor
  · intro k η p J a x hη hp hunit hJ hχ hx
    let μ := realParameterSystem.selfDualMeasure a
    let : SigmaFinite μ.measure := by
      change SigmaFinite (realSelfDualMeasure a).measure
      infer_instance
    obtain ⟨P, hP, hden⟩ := segmentBoundary_of_twoBlocks k
      (fun i => (p i).character.toMonoidHom) _ J μ unnormalizedPresentationExistence.1
      (fun i => (hJ i).1) hχ (characterPairBoundaryPresentation.1 (p 0) (p 1) (k 0) (k 1)
        (hunit 0).1 (hunit 1).1)
    exact discreteSeriesCharacterSegmentSwap.1 k η p J a x P hη hp hunit hJ hP
      (congrFun hden) hx
  · intro k η p J a x hη hp hunit hJ hχ hx
    let μ := complexParameterSystem.selfDualMeasure a
    let : SigmaFinite μ.measure := by
      change SigmaFinite (complexSelfDualMeasure a).measure
      infer_instance
    obtain ⟨P, hP, hden⟩ := segmentBoundary_of_twoBlocks k
      (fun i => (p i).character.toMonoidHom) _ J μ unnormalizedPresentationExistence.2
      (fun i => (hJ i).1) hχ (characterPairBoundaryPresentation.2 (p 0) (p 1) (k 0) (k 1)
        (hunit 0) (hunit 1))
    exact discreteSeriesCharacterSegmentSwap.2 k η p J a x P hη hp hunit hJ hP
      (congrFun hden) hx

end Langlands.NormalizedIntertwining.Archimedean
