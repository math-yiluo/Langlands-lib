import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointBandSegmentExchange

/-! # The range comparison in the final suffix exchange -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private after_retained_lt from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixExchange
open private head_after_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixReversal
open private suffixInsertionKey suffixInsertionPosition_lt_iff from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixInsertion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem suffixInsertion_intervalExchangeOrder {N : ℕ} {B : BlockShape N}
    (t : Fin B.length → ℂ) (head : Fin B.length) (chosen : Finset (Fin B.length)) :
    let level := fun i => (t i).re
    Antitone level → (∀ j ∈ chosen, level j < level head) →
    let c := segmentSuffixCut level (level head + 1)
    let d := segmentSuffixCut level (level head)
    let after := segmentSuffixInsertionPosition true d chosen head
    ∀ h : c + (d - 1 - c) + (chosen.card + 1) ≤ B.length,
      let ρ := reverseInterval (c + (d - 1 - c)) (chosen.card + 1) h
      IntervalExchangeOrder c (d - 1 - c) (chosen.card + 1)
        (permutedParameter (B := B) (ρ * after) t) := by
  intro level hlevel hchosen c d after h ρ
  have hc : c ≤ head.val := by
    apply le_of_not_gt
    intro hh
    have := (lt_segmentSuffixCut_iff hlevel).mp hh
    linarith
  have hhead : head.val < d := (lt_segmentSuffixCut_iff hlevel).mpr le_rfl
  have hd : d ≤ B.length := Finset.sup_le_iff.mpr fun i _ => i.isLt
  have hstart : c + (d - 1 - c) = d - 1 := by omega
  have hend : c + (d - 1 - c) + (chosen.card + 1) = d + chosen.card := by omega
  have hpositions (j : Fin B.length) (hj : j ∈ chosen) : d ≤ j.val :=
    le_of_not_gt fun hj' => (not_le_of_gt (hchosen j hj)) ((lt_segmentSuffixCut_iff hlevel).mp hj')
  obtain ⟨_, _, hactive⟩ := discreteSeriesSuffixExchange B.length level head chosen hlevel hchosen
  have hAsc {p q : Fin B.length} (hp : p ∈ insert head chosen) (hq : q ∈ insert head chosen)
      (hpq : after p < after q) : level p ≤ level q := by
    rcases Finset.mem_insert.mp hp with hp | hp
    · subst p
      have hpq' : (after head).val < (after q).val := hpq
      have hlast := head_after_val (chosen := chosen) hd hhead hpositions
      have hqend := ((hactive q).mpr hq).2
      change (after head).val = d - 1 + chosen.card at hlast
      change (after q).val < d + chosen.card at hqend
      omega
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      exact (hchosen p hp).le
    have hnp : p ≠ head := fun e => (not_lt_of_ge (e ▸ hpositions p hp)) hhead
    have hnq : q ≠ head := fun e => (not_lt_of_ge (e ▸ hpositions q hq)) hhead
    change segmentSuffixInsertionPosition true d chosen head p <
      segmentSuffixInsertionPosition true d chosen head q at hpq
    rw [suffixInsertionPosition_lt_iff] at hpq
    simp only [suffixInsertionKey, hnp, hnq, not_lt_of_ge (hpositions p hp),
      not_lt_of_ge (hpositions q hq), hp, hq, ite_true, ite_false] at hpq
    have hpB := p.isLt
    have hqB := q.isLt
    exact hlevel (show q.val ≤ p.val by omega)
  have hreverse (i : Fin B.length) (hi : d - 1 ≤ i.val) (hi' : i.val < d + chosen.card) :
      (ρ⁻¹ i).val = d - 1 + (d + chosen.card - 1 - i.val) := by
    change (reverseInterval _ _ h i).val = _
    rw [reverseInterval_apply_val, hstart, show d - 1 + (chosen.card + 1) = d + chosen.card by omega,
      ite_eq_left ⟨hi, hi'⟩]
  have hmem (i : Fin B.length) (hi : d - 1 ≤ i.val) (hi' : i.val < d + chosen.card) :
      after⁻¹ (ρ⁻¹ i) ∈ insert head chosen := by
    have hrev := hreverse i hi hi'
    apply (hactive _).mp
    change d - 1 ≤ (after (after.symm (ρ⁻¹ i))).val ∧
      (after (after.symm (ρ⁻¹ i))).val < d + chosen.card
    rw [after.apply_symm_apply]
    omega
  refine ⟨?_, ?_⟩
  · intro i j hi hj hij
    have hij' : i.val < j.val := hij
    have hi₀ := hreverse i (by omega) (by omega)
    have hj₀ := hreverse j (by omega) (by omega)
    change level (after⁻¹ (ρ⁻¹ j)) ≤ level (after⁻¹ (ρ⁻¹ i))
    apply hAsc (hmem j (by omega) (by omega)) (hmem i (by omega) (by omega))
    change after (after.symm (ρ⁻¹ j)) < after (after.symm (ρ⁻¹ i))
    rw [after.apply_symm_apply, after.apply_symm_apply]
    exact (show (ρ⁻¹ j).val < (ρ⁻¹ i).val by omega)
  · intro i j hi hi' hj hj'
    have hfix : (ρ⁻¹ i).val = i.val := by
      change (reverseInterval _ _ h i).val = i.val
      rw [reverseInterval_apply_val, ite_eq_right (by omega)]
    have hkeep := (after_retained_lt (chosen := chosen) hd hhead (after⁻¹ (ρ⁻¹ i))).mp
      (show (after (after.symm (ρ⁻¹ i))).val < d - 1 by rw [after.apply_symm_apply, hfix]; omega)
    have hkeep' : level head ≤ level (after⁻¹ (ρ⁻¹ i)) :=
      (lt_segmentSuffixCut_iff hlevel).mp hkeep.1
    have hsmall : level (after⁻¹ (ρ⁻¹ j)) ≤ level head := by
      rcases Finset.mem_insert.mp (hmem j (by omega) (by omega)) with he | hmem'
      · rw [he]
      · exact (hchosen _ hmem').le
    exact hsmall.trans hkeep'

private def SuffixFinalRangeComparison {F : Type} [RCLike F] [MeasurableSpace F]
    {N : ℕ} {B : BlockShape N} (S : ParameterSystem F) (a : Fˣ) (π : Blocks F B)
    (t : Fin B.length → ℂ) (start left right : ℕ) (h : start + left + right ≤ B.length)
    (σ : Equiv.Perm (Fin B.length)) : Prop :=
  let R := reverseInterval (start + left) right h
  let W := reverseInterval start right (by omega : start + right ≤ B.length)
  let B₁ := permutedShape B σ
  let π₁ := permutedBlocks σ π
  let t₁ := permutedParameter (B := B) σ t
  IsNormalizedHolomorphicAt S a (σ * R) π t ∧
    IsNormalizedHolomorphicAt S a (B := B₁) W π₁ t₁ ∧
    (BandSegmentLocalRangeAt S a π start left right h t →
      ∀ (U : InducedMap π t (permutedBlocks (σ * R) π) (permutedParameter (σ * R) t))
        (V : InducedMap (B := B₁) π₁ t₁ (permutedBlocks (B := B₁) W π₁)
          (permutedParameter (B := B₁) W t₁)),
        IsNormalizedValue S a (σ * R) π t U →
        IsNormalizedValue S a (B := B₁) W π₁ t₁ V →
        inducedFunctionRange U = inducedFunctionRange (B := B₁) (π := π₁) (x := t₁) V)

/-- In the order before the enlarged suffix is reversed, the final suffix
exchange compares the composite range with the reversal at the new position. -/
def DiscreteSeriesSuffixFinalRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (t : Fin B.length → ℂ) (head : Fin B.length) (chosen : Finset (Fin B.length)),
    let level := fun i => (t i).re
    Antitone level → (∀ j ∈ chosen, level j < level head) →
    let c := segmentSuffixCut level (level head + 1)
    let d := segmentSuffixCut level (level head)
    let after := segmentSuffixInsertionPosition true d chosen head
    let next := segmentSuffixPosition c (insert head chosen)
    ∃ h : c + (d - 1 - c) + (chosen.card + 1) ≤ B.length,
      let ρ := reverseInterval (c + (d - 1 - c)) (chosen.card + 1) h
      let B₀ := permutedShape B (ρ * after)
      let π₀ := permutedBlocks (ρ * after) π
      let t₀ := permutedParameter (B := B) (ρ * after) t
      SuffixFinalRangeComparison S a (B := B₀) π₀ t₀ c (d - 1 - c) (chosen.card + 1) h (next * after⁻¹)

set_option maxHeartbeats 6000000 in
private theorem suffixFinalRange_of_band {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hX : DiscreteSeriesOrderedBandSegmentExchangeFor F S) :
    DiscreteSeriesSuffixFinalRangeFor F S := by
  intro a N B π hπ t head chosen level ht hchosen c d after next
  obtain ⟨h, hσ, _⟩ := discreteSeriesSuffixExchange B.length level head chosen ht hchosen
  refine ⟨h, ?_⟩
  intro ρ B₀ π₀ t₀
  let τ := exchangeAdjacentIntervals c (d - 1 - c) (chosen.card + 1) h
  have hperm : next * after⁻¹ = τ := hσ
  rw [hperm]
  let W := reverseInterval c (chosen.card + 1) (by omega : c + (chosen.card + 1) ≤ B.length)
  have hπ₀ (i : Fin B₀.length) := hπ ((ρ * after)⁻¹ i)
  have horder : IntervalExchangeOrder c (d - 1 - c) (chosen.card + 1) t₀ :=
    suffixInsertion_intervalExchangeOrder (B := B) t head chosen ht hchosen h
  obtain ⟨htρ, _, htD, htV⟩ := intervalExchange_inversion_nonneg (B := B₀)
    c (d - 1 - c) (chosen.card + 1) h t₀ horder
  have htU := inversion_real_nonneg_mul (B := B₀) ρ τ t₀ htρ htD
  refine ⟨hH a N B₀ π₀ hπ₀ (τ * ρ) t₀ (fun p hp => ?_),
    hH a N (permutedShape B₀ τ) (permutedBlocks (B := B₀) τ π₀) (fun i => hπ₀ (τ⁻¹ i)) W
      (permutedParameter (B := B₀) τ t₀) (fun p hp => ?_), ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (htU p hp)
  · exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (htV p hp)
  intro hlocal U V hU hV
  obtain ⟨A, hA⟩ := exists_normalizedValue_of_nonnegativeInversions hH a π₀ hπ₀ ρ t₀ htρ
  obtain ⟨D, hD⟩ := exists_normalizedValue_of_nonnegativeInversions hH a (permutedBlocks (B := B₀) ρ π₀)
    (fun i => hπ₀ (ρ⁻¹ i)) τ (permutedParameter (B := B₀) ρ t₀) htD
  have hcomp := normalizedValue_compAt (hC a N B₀ π₀ hπ₀ ρ τ) t₀ hA hD hU
  change Set.range (fun f => (U.val f : GeneralLinear N F → ℂ)) = _
  rw [hcomp]
  exact hX a N B₀ π₀ hπ₀ c (d - 1 - c) (chosen.card + 1) h t₀ horder hlocal A D V hA hD hV

/-- The final suffix exchange range criterion over both archimedean fields. -/
def DiscreteSeriesSuffixFinalRangeStatement : Prop :=
  DiscreteSeriesSuffixFinalRangeFor ℝ realParameterSystem ∧
    DiscreteSeriesSuffixFinalRangeFor ℂ complexParameterSystem

theorem discreteSeriesSuffixFinalRange : DiscreteSeriesSuffixFinalRangeStatement :=
  ⟨suffixFinalRange_of_band realDiscreteSeriesNormalizedCocycle
      realDiscreteInversionHolomorphy discreteSeriesOrderedBandSegmentExchange.1,
    suffixFinalRange_of_band ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
      discreteSeriesInversionHalfPlane.1 discreteSeriesOrderedBandSegmentExchange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
