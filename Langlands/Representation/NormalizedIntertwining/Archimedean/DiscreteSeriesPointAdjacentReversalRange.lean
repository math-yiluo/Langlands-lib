import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedReversalRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDominanceRange

/-! # Reversal ranges under an adjacent segment exchange -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private NonnegativeInversions from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedReversalRange
open private reversalInversions_nonnegative from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDominanceRange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Equality of decreasing-source and consecutive reversal ranges in segment coordinates. -/
abbrev SegmentDecreasingReversalRangeAt (S : ParameterSystem F) (a : Fˣ) {m : ℕ}
    (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin m → ℂ) : Prop :=
  DecreasingReversalRangeAt S a (B := segmentShape n k) (segmentBlocks k δ)
    (segmentParameter k x) (segmentReversal k)

private theorem nonnegativeInversions_relabel {r r' : ℕ} (hr : r' = r)
    {p : Equiv.Perm (Fin r)} {p' : Equiv.Perm (Fin r')} {v : Fin r → ℂ} {v' : Fin r' → ℂ}
    (hp : HEq p' p) (hv : HEq v' v) (h : NonnegativeInversions p' v') :
    NonnegativeInversions p v := by
  subst r'
  cases hp
  cases hv
  exact h

omit [MeasurableSpace F] in
set_option maxHeartbeats 2100000 in
private theorem nonnegativeInversions_reindexed {m : ℕ} (n k : Fin m → ℕ)
    (δ : ∀ i, Block F (n i + 1)) (x : Fin m → ℂ) (τ : Equiv.Perm (Fin m)) :
    let c := segmentReindexPermutation k τ
    NonnegativeInversions (c * segmentReversal k * c⁻¹)
      (permutedParameter (B := segmentShape n k) c (segmentParameter k x)) := by
  intro c
  obtain ⟨_, _, ht⟩ := segmentReindexPermutation_inducingData k τ n δ x
  exact nonnegativeInversions_relabel (segmentReindexLength k τ)
    (segmentReindexPermutation_reversal k τ) ht.symm
    (reversalInversions_nonnegative (k ∘ τ) (x ∘ τ))

set_option maxHeartbeats 2700000 in
private theorem decreasingReversalRange_permuted {a : Fˣ} {N : ℕ} {B B' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'} {t : Fin B.length → ℂ} {t' : Fin B'.length → ℂ}
    {c w : Equiv.Perm (Fin B.length)} {c' w' : Equiv.Perm (Fin B'.length)}
    (hB : B = B') (hπ : HEq π π') (ht : HEq t t') (hc : HEq c c') (hw : HEq w w')
    (h : DecreasingReversalRangeAt S a (B := permutedShape B c) (permutedBlocks c π)
      (permutedParameter c t) (c * w * c⁻¹)) :
    DecreasingReversalRangeAt S a (B := permutedShape B' c') (permutedBlocks c' π')
      (permutedParameter c' t') (c' * w' * (c')⁻¹) := by
  subst B'
  cases hπ
  cases ht
  cases hc
  cases hw
  exact h

/-- An adjacent exchange with unseparated endpoints preserves the equality
between the decreasing-source range and the consecutive reversal range. -/
def DiscreteSeriesAdjacentReversalRangeTransferFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (m start : ℕ) (h : start + (1 + 1) ≤ m)
    (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin m → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y) →
    (let i : Fin m := ⟨start, by omega⟩; let j : Fin m := ⟨start + 1, by omega⟩
      ¬ SegmentEndpointsSeparated ((x i).re - (k i : ℝ) / 2) ((x i).re + (k i : ℝ) / 2)
        ((x j).re - (k j : ℝ) / 2) ((x j).re + (k j : ℝ) / 2)) →
    SegmentDecreasingReversalRangeAt S a n k δ x →
    let τ := adjacentSegmentTransposition h
    SegmentDecreasingReversalRangeAt S a (n ∘ τ) (k ∘ τ) (fun i => δ (τ i)) (x ∘ τ)

set_option maxHeartbeats 7500000 in
set_option maxRecDepth 1800 in
private theorem adjacentReversalRange
    (hGroup : DiscreteSeriesGroupedRangeFor F S) (hTransfer : DiscreteSeriesGroupedReversalRangeFor F S) :
    DiscreteSeriesAdjacentReversalRangeTransferFor F S := by
  intro hI a m start h n k δ x hδ hx hRange τ
  let B := groupedSegmentShape n k h
  let R := groupedSegmentRefinement n k h
  let π := groupedSegmentBlocks n k h δ
  let v := groupedSegmentParameter n k h x
  let c : ∀ i, Equiv.Perm (Fin (R i).length) := fun i =>
    segmentReindexPermutation (k ∘ groupedSegmentIndex n k h i) (groupedAdjacentSegmentOrder h n k i)
  let w := groupedSegmentReversal n k h
  let T := blockDiagonalRefinement B R c
  let ε := fun i => permutedBlocks (B := R i) (c i) (π i)
  let y := fun i => permutedParameter (B := R i) (c i) (v i)
  let z := fun i => c i * w i * (c i)⁻¹
  let W := internalRefinementPermutation B R w
  let f := internalRefinementPermutation B R c
  have hFlatten := groupedSegmentRefinement_flatten n k h
  obtain ⟨hBlocks, hParam⟩ := groupedSegmentRefinement_inducingData n k h δ x
  have hW := groupedSegmentRefinement_reversal n k h
  have hInitial : DecreasingReversalRangeAt S a (flattenedBlocks π) (complexRefinedParameter B R v 0) W :=
    decreasingReversalRange_relabel rfl (heq_of_eq hFlatten.symm) hBlocks.symm hParam.symm hW.symm hRange
  have hπ (i : Fin B.length) (j : Fin (R i).length) :=
    hδ (groupedSegmentIndex n k h i ((segmentPosition (k ∘ groupedSegmentIndex n k h i)).symm j).1)
  have hw (i : Fin B.length) : NonnegativeInversions (w i) (v i) :=
    reversalInversions_nonnegative (k ∘ groupedSegmentIndex n k h i) (x ∘ groupedSegmentIndex n k h i)
  have hz (i : Fin B.length) : NonnegativeInversions (z i) (y i) :=
    nonnegativeInversions_reindexed (n ∘ groupedSegmentIndex n k h i)
      (k ∘ groupedSegmentIndex n k h i) (fun j => δ (groupedSegmentIndex n k h i j))
      (x ∘ groupedSegmentIndex n k h i) (groupedAdjacentSegmentOrder h n k i)
  have hNew := hTransfer a _ B R π v c w hπ hw (hGroup hI a m start h n k δ x hδ hx) hz hInitial
  have hf := discreteSeriesGroupedAdjacent m start h n k
  obtain ⟨hShape', hBlocks', hParam'⟩ := permutedRefinement_inducingData B R c π 0 v
  have hW' : internalRefinementPermutation B T z = f * W * f⁻¹ := by
    change internalRefinementPermutation B R (fun i => (c i * w i) * (c i)⁻¹) = f * W * f⁻¹
    rw [internalRefinementPermutation_mul, internalRefinementPermutation_mul, internalRefinementPermutation_inv]
  have hGrouped : DecreasingReversalRangeAt S a (B := permutedShape (B.flatten R) f)
      (permutedBlocks f (flattenedBlocks π)) (permutedParameter f (complexRefinedParameter B R v 0))
      (f * W * f⁻¹) :=
    decreasingReversalRange_relabel rfl (heq_of_eq hShape'.symm) hBlocks'.symm
      (heq_of_eq hParam'.symm) (heq_of_eq hW') hNew
  have hConjugated :=
    decreasingReversalRange_permuted hFlatten hBlocks hParam hf hW hGrouped
  obtain ⟨hShape'', hBlocks'', hParam''⟩ := segmentReindexPermutation_inducingData k τ n δ x
  have hRank : (∑ i, (k i + 1) * (n i + 1)) = ∑ i, ((k ∘ τ) i + 1) * ((n ∘ τ) i + 1) :=
    (Fintype.sum_equiv τ _ _ (fun _ => rfl)).symm
  exact decreasingReversalRange_relabel hRank hShape'' hBlocks'' hParam''
    (segmentReindexPermutation_reversal k τ).symm hConjugated

/-- The adjacent exchange of reversal range equalities over ℝ and ℂ. -/
def DiscreteSeriesAdjacentReversalRangeTransferStatement : Prop :=
  DiscreteSeriesAdjacentReversalRangeTransferFor ℝ realParameterSystem ∧
  DiscreteSeriesAdjacentReversalRangeTransferFor ℂ complexParameterSystem

theorem discreteSeriesAdjacentReversalRangeTransfer : DiscreteSeriesAdjacentReversalRangeTransferStatement :=
  ⟨adjacentReversalRange discreteSeriesGroupedRange.1 discreteSeriesGroupedReversalRange.1,
    adjacentReversalRange discreteSeriesGroupedRange.2 discreteSeriesGroupedReversalRange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
