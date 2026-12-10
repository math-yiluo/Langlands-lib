import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingSplit
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixRange
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

/-! # The regular range after extracting the leading segment -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private normalizedValue_comp_apply_of_perm_eq normalizedValue_postcompose_range from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointBandSegmentExchange
open private reverseInterval_inversions from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentExchangeRegularity
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 3600000 in
private theorem suffixRangeAt_postcompose (hC : DiscreteSeriesNormalizedCocycleFor F S)
    {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B} {t : Fin B.length → ℂ}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    {e R v w : Equiv.Perm (Fin B.length)} (hR : R * R = 1) (hw : v * e = w)
    (hSuffix : DiscreteSeriesSuffixRangeAt S a π t e R) :
    let pre := R * e
    let B₀ := permutedShape B pre
    let π₀ := permutedBlocks pre π
    let t₀ := permutedParameter (B := B) pre t
    let Be := permutedShape B e
    let πe := permutedBlocks e π
    let te := permutedParameter (B := B) e t
    ∀ {D : InducedMap πe te (permutedBlocks (B := Be) v πe) (permutedParameter (B := Be) v te)}
      {H : InducedMap π t (permutedBlocks w π) (permutedParameter (B := B) w t)}
      {K : InducedMap π₀ t₀ (permutedBlocks (B := B₀) (v * R) π₀)
        (permutedParameter (B := B₀) (v * R) t₀)},
      IsNormalizedValue S a (B := Be) v πe te D →
      IsNormalizedValue S a (B := B) w π t H →
      IsNormalizedValue S a (B := B₀) (v * R) π₀ t₀ K →
      inducedFunctionRange H = inducedFunctionRange K := by
  intro pre B₀ π₀ t₀ Be πe te D H K hD hH hK
  obtain ⟨A, hA, V, hV, hAV⟩ := hSuffix
  have hpre : R * pre = e := by
    change R * (R * e) = e
    rw [← mul_assoc, hR, one_mul]
  obtain ⟨D₀, hD₀, hMiddle⟩ := normalizedValue_postcompose_range
    (B := B) (π := π) (t := t) hpre V.val A.val hD hAV.symm
  have hComposition (f : inducedKFinite π t) :
      (H.val f : GeneralLinear N F → ℂ) = D.val (A.val f) :=
    normalizedValue_comp_apply_of_perm_eq (B := B) (π := π) (t := t)
      hw (hC a N B π hπ e v) hA hD hH f
  have hComparison (f : inducedKFinite π₀ t₀) :
      (K.val f : GeneralLinear N F → ℂ) = D₀.val (V.val f) :=
    normalizedValue_comp_apply_of_perm_eq (B := B₀) (π := π₀) (t := t₀)
      rfl (hC a N B₀ π₀ (fun i => hπ (pre⁻¹ i)) R v) hV hD₀ hK f
  calc
    inducedFunctionRange H =
        Set.range (fun f : inducedKFinite π t => (D.val (A.val f) : GeneralLinear N F → ℂ)) :=
      congrArg Set.range (funext hComposition)
    _ = Set.range (fun f : inducedKFinite π₀ t₀ => (D₀.val (V.val f) : GeneralLinear N F → ℂ)) :=
      hMiddle.symm
    _ = inducedFunctionRange K := congrArg Set.range (funext hComparison).symm

set_option maxHeartbeats 1600000 in
private theorem leadingReversal_inversions_nonneg {m : ℕ} (k : Fin (m + 1) → ℕ)
    (μ : Fin (m + 1) → ℂ) (u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hmax : ∀ i, (μ i).re + (k i : ℝ) / 2 ≤ (μ 0).re + (k 0 : ℝ) / 2)
    (ht : Antitone fun j => (segmentParameter k μ (u j)).re)
    (h : 0 + (k 0 + 1) ≤ ∑ i, (k i + 1)) :
    let e := segmentSuffixStage k μ u 0 0
    let R := reverseInterval 0 (k 0 + 1) h
    let t₀ := fun j => segmentParameter k μ (u ((R * e)⁻¹ j))
    ∀ p ∈ permutationInversions _ R, 0 ≤ (t₀ p.1 - t₀ p.2).re := by
  intro e R t₀ p hp
  let E := leadingSegmentPositions k
  obtain ⟨q, hsplit, _, _⟩ := discreteSeries_leadingSegmentSplit m k μ u hmax ht h
  have hleading (j : Fin (k 0 + 1)) :
      t₀ (E (.inl j)) = segmentParameter k μ (segmentPosition k ⟨0, j⟩) := by
    change segmentParameter k μ ((u * (R * e)⁻¹) (E (.inl j))) = _
    change u * (R * e)⁻¹ = E.permCongr ((1 : Equiv.Perm (Fin (k 0 + 1))).sumCongr q) at hsplit
    rw [hsplit, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg (segmentParameter k μ) (leadingSegmentPositions_inl k j)
  have ⟨hij, _, hj⟩ := (reverseInterval_inversions 0 (k 0 + 1) h p.1 p.2).mp hp
  let i : Fin (k 0 + 1) := ⟨p.1.val, by omega⟩
  let j : Fin (k 0 + 1) := ⟨p.2.val, by omega⟩
  have hiE : E (.inl i) = p.1 := Fin.ext rfl
  have hjE : E (.inl j) = p.2 := Fin.ext rfl
  have hval : (i.val : ℝ) ≤ j.val := by
    exact_mod_cast (show i.val ≤ j.val from hij.le)
  rw [← hiE, ← hjE, hleading, hleading, segmentParameter_position, segmentParameter_position]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  linarith

/-- In decreasing fine order, with the largest upper endpoint first, the composite
has the range of the remainder preceded by reversal of the extracted leading segment. -/
def DiscreteSeriesLeadingRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (m : ℕ) (n k : Fin (m + 1) → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (μ : Fin (m + 1) → ℂ) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    (∀ i, (μ i).re + (k i : ℝ) / 2 ≤ (μ 0).re + (k 0 : ℝ) / 2) →
    Antitone (fun j => (segmentParameter k μ (u j)).re) →
    let B := segmentShape n k
    let B' := permutedShape B u⁻¹
    let π' := permutedBlocks (B := B) u⁻¹ (segmentBlocks k π)
    let t := permutedParameter (B := B) u⁻¹ (segmentParameter k μ)
    ∀ H, IsNormalizedValue S a (B := B') (segmentReversal k * u) π' t H →
    ∃ h : 0 + (k 0 + 1) ≤ B'.length,
      let e := segmentSuffixStage k μ u 0 0
      let R := reverseInterval (r := ∑ i, (k i + 1)) 0 (k 0 + 1) h
      let v := segmentLeadingRemainder k μ u
      let pre := R * e
      let B₀ := permutedShape B' pre
      let π₀ := permutedBlocks (B := B') pre π'
      let t₀ := permutedParameter (B := B') pre t
      ∃ K, IsNormalizedValue S a (B := B₀) (v * R) π₀ t₀ K ∧
        inducedFunctionRange H = inducedFunctionRange K

set_option maxHeartbeats 4800000 in
private theorem leadingRange (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hRange : DiscreteSeriesSuffixRangeFor F S) : DiscreteSeriesLeadingRangeFor F S := by
  intro hI a m n k π hπ μ u hmax ht B B' π' t H hHVal
  obtain ⟨h, hSuffix⟩ := discreteSeriesSuffixRange_of_maximalEnd hRange hI a n k π hπ μ u 0 hmax ht
  let e := segmentSuffixStage k μ u 0 0
  let R := reverseInterval (r := ∑ i, (k i + 1)) 0 (k 0 + 1) h
  let v := segmentLeadingRemainder k μ u
  let pre := R * e
  let B₀ := permutedShape B' pre
  let π₀ := permutedBlocks (B := B') pre π'
  let t₀ := permutedParameter (B := B') pre t
  let Be := permutedShape B' e
  let πe := permutedBlocks (B := B') e π'
  let te := permutedParameter (B := B') e t
  have hπ' (j : Fin B'.length) : (π' j).IsIrreducibleAdmissible ∧
      ∃ x : ℝ, IsDiscreteSeriesBlock S (π' j) x := hπ ((segmentPosition k).symm (u j)).1
  have hπe (j : Fin Be.length) := hπ' (e⁻¹ j)
  have hπ₀ (j : Fin B₀.length) := hπ' (pre⁻¹ j)
  have hw : v * e = segmentReversal k * u := by
    simp [v, segmentLeadingRemainder, e, mul_assoc]
  have hRR : R * R = 1 := mul_inv_cancel R
  have hVInv : ∀ p ∈ permutationInversions Be.length v, 0 ≤ (te p.1 - te p.2).re :=
    (discreteSeries_leadingSegmentRemainder m k μ u hmax ht).2
  have hRInv : ∀ p ∈ permutationInversions B₀.length R, 0 ≤ (t₀ p.1 - t₀ p.2).re :=
    leadingReversal_inversions_nonneg k μ u hmax ht h
  have hCompInv : ∀ p ∈ permutationInversions B₀.length (v * R), 0 ≤ (t₀ p.1 - t₀ p.2).re := by
    apply inversion_real_nonneg_mul (B := B₀) R v t₀ hRInv
    intro p hp
    change 0 ≤ (permutedParameter (B := B') (R * pre) t p.1 -
      permutedParameter (B := B') (R * pre) t p.2).re
    rw [show R * pre = e by change R * (R * e) = e; rw [← mul_assoc, hRR, one_mul]]
    exact hVInv p hp
  obtain ⟨D, hD⟩ := exists_normalizedValue_of_nonnegativeInversions hH a πe hπe v te hVInv
  obtain ⟨K, hK⟩ := exists_normalizedValue_of_nonnegativeInversions hH a π₀ hπ₀ (v * R) t₀ hCompInv
  refine ⟨h, K, hK, ?_⟩
  exact suffixRangeAt_postcompose hC (B := B') (π := π') (t := t) hπ' hRR hw hSuffix hD hHVal hK

/-- Leading-segment extraction and its normalized range comparison over ℝ and ℂ. -/
def DiscreteSeriesLeadingRangeStatement : Prop :=
  DiscreteSeriesLeadingRangeFor ℝ realParameterSystem ∧
    DiscreteSeriesLeadingRangeFor ℂ complexParameterSystem

theorem discreteSeriesLeadingRange : DiscreteSeriesLeadingRangeStatement :=
  ⟨leadingRange realDiscreteSeriesNormalizedCocycle
      realDiscreteInversionHolomorphy discreteSeriesSuffixRange.1,
    leadingRange ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
      discreteSeriesInversionHalfPlane.1 discreteSeriesSuffixRange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
