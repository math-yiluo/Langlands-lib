import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixStageRange

/-! # The suffix extraction range invariant -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem suffixRangeAt_one {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) (t : Fin B.length → ℂ) :
    DiscreteSeriesSuffixRangeAt S a π t 1 1 := by
  choose x d hd _ _ using hπ
  let Q := identityPresentation π
  have hQ : IsNormalizedValue S a (B := B) 1 π t (Q.value t) :=
    ⟨Q, identityPresentation_isNormalized S a π (ds := fun i => [d i]) hd, one_ne_zero, rfl⟩
  exact ⟨Q.value t, hQ, Q.value t, hQ, rfl⟩

private theorem reverseInterval_zeroLength {r start : ℕ} (h : start + 0 ≤ r) :
    reverseInterval start 0 h = 1 := by
  apply Equiv.ext
  intro j
  apply Fin.ext
  rw [reverseInterval_apply_val, ite_eq_right (by omega)]
  rfl

private theorem segmentSuffixEntries_empty {m : ℕ} (k : Fin m → ℕ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) :
    segmentSuffixEntries k u i (k i + 1) = ∅ := by
  unfold segmentSuffixEntries
  rw [Finset.filter_false_of_mem]
  · exact Finset.image_empty _
  · intro j _
    exact j.isLt.not_ge

/-- The suffix extraction and reversal have equal ranges at every stage in a
weakly decreasing fine source, under endpoint pair irreducibility. -/
def DiscreteSeriesSuffixRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (μ : Fin m → ℂ) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m),
      let B := segmentShape n k
      let B' := permutedShape B u⁻¹
      let π' := permutedBlocks (B := B) u⁻¹ (segmentBlocks k π)
      let t := permutedParameter (B := B) u⁻¹ (segmentParameter k μ)
      let level := fun p => (t p).re
      Antitone level →
      let cut := fun d : ℕ => segmentSuffixCut level ((μ i).re + (k i : ℝ) / 2 - (d : ℝ) + 1)
      let len := fun d => (segmentSuffixEntries k u i d).card
      ∀ d ≤ k i + 1, ∃ h : cut d + len d ≤ B'.length,
        DiscreteSeriesSuffixRangeAt S a (B := B') π' t (segmentSuffixStage k μ u i d)
          (reverseInterval (cut d) (len d) h)

set_option maxHeartbeats 1500000 in
private theorem suffixRange (hStep : DiscreteSeriesSuffixRangeStepFor F S) :
    DiscreteSeriesSuffixRangeFor F S := by
  intro hI a m n k π hπ μ u i B B' π' t level ht cut len d hd
  let P (j : ℕ) := ∃ h : cut j + len j ≤ B'.length,
    DiscreteSeriesSuffixRangeAt S a (B := B') π' t (segmentSuffixStage k μ u i j)
      (reverseInterval (cut j) (len j) h)
  have hbase : P (k i + 1) := by
    change ∃ h : cut (k i + 1) + len (k i + 1) ≤ B'.length, _
    have hcut : cut (k i + 1) ≤ B'.length := Finset.sup_le fun p _ => p.isLt
    have hlen : len (k i + 1) = 0 := by
      change (segmentSuffixEntries k u i (k i + 1)).card = 0
      rw [segmentSuffixEntries_empty, Finset.card_empty]
    rw [hlen, segmentSuffixStage_empty]
    refine ⟨Nat.add_zero _ ▸ hcut, ?_⟩
    rw [reverseInterval_zeroLength]
    exact suffixRangeAt_one (fun j => (hπ ((segmentPosition k).symm (u j)).1).2) t
  have hnext (j : ℕ) (hj : j < k i + 1) (hprev : P (j + 1)) : P j :=
    hStep hI a m n k π hπ μ u i ⟨j, hj⟩ ht hprev
  exact Nat.decreasingInduction (motive := fun j _ => P j) hnext hbase hd

/-- The suffix range invariant over ℝ and ℂ. -/
def DiscreteSeriesSuffixRangeStatement : Prop :=
  DiscreteSeriesSuffixRangeFor ℝ realParameterSystem ∧
    DiscreteSeriesSuffixRangeFor ℂ complexParameterSystem

theorem discreteSeriesSuffixRange : DiscreteSeriesSuffixRangeStatement :=
  ⟨suffixRange discreteSeriesSuffixRangeStep.1, suffixRange discreteSeriesSuffixRangeStep.2⟩

private theorem segmentSuffixCut_above_maximalEnd {m : ℕ} (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m)
    (hi : ∀ j, (μ j).re + (k j : ℝ) / 2 ≤ (μ i).re + (k i : ℝ) / 2) :
    segmentSuffixCut (fun p => (segmentParameter k μ (u p)).re)
      ((μ i).re + (k i : ℝ) / 2 + 1) = 0 := by
  unfold segmentSuffixCut
  rw [Finset.filter_false_of_mem]
  · simp
  · intro p _ hp
    let j := (segmentPosition k).symm (u p)
    have h := hi j.1
    have hj : 0 ≤ (j.2.val : ℝ) := Nat.cast_nonneg _
    change (μ i).re + (k i : ℝ) / 2 + 1 ≤ (segmentParameter k μ (u p)).re at hp
    simp only [segmentParameter, Complex.add_re, Complex.ofReal_re] at hp
    change (μ i).re + (k i : ℝ) / 2 + 1 ≤ (k j.1 : ℝ) / 2 - j.2.val + (μ j.1).re at hp
    linarith

private theorem segmentSuffixEntries_card_zero {m : ℕ} (k : Fin m → ℕ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) :
    (segmentSuffixEntries k u i 0).card = k i + 1 := by
  have hinj : Function.Injective (segmentSuffixEntry k u i) := by
    intro p q hpq
    have he : (⟨i, p⟩ : Σ j, Fin (k j + 1)) = ⟨i, q⟩ :=
      (segmentPosition k).injective (u.symm.injective hpq)
    exact Fin.ext (congrArg (fun j : Σ j, Fin (k j + 1) => j.2.val) he)
  rw [segmentSuffixEntries, Finset.filter_true_of_mem (fun j _ => Nat.zero_le j.val),
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- For a segment with maximal upper endpoint, the invariant compares extraction
of the full segment with reversal of the initial interval of its length. -/
theorem discreteSeriesSuffixRange_of_maximalEnd (hRange : DiscreteSeriesSuffixRangeFor F S)
    (hI : DiscreteSeriesEndpointPairIrreducibilityFor F S)
    (a : Fˣ) {m : ℕ} (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (μ : Fin m → ℂ) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m)
    (hi : ∀ j, (μ j).re + (k j : ℝ) / 2 ≤ (μ i).re + (k i : ℝ) / 2)
    (ht : Antitone fun j => (segmentParameter k μ (u j)).re) :
    let B := segmentShape n k
    let B' := permutedShape B u⁻¹
    let π' := permutedBlocks (B := B) u⁻¹ (segmentBlocks k π)
    let t := permutedParameter (B := B) u⁻¹ (segmentParameter k μ)
    ∃ h : 0 + (k i + 1) ≤ B'.length,
      DiscreteSeriesSuffixRangeAt S a (B := B') π' t (segmentSuffixStage k μ u i 0)
        (reverseInterval 0 (k i + 1) h) := by
  intro B B' π' t
  let P (cut len : ℕ) := ∃ h : cut + len ≤ B'.length,
    DiscreteSeriesSuffixRangeAt S a (B := B') π' t (segmentSuffixStage k μ u i 0)
      (reverseInterval cut len h)
  let cut := segmentSuffixCut (fun p => (segmentParameter k μ (u p)).re)
    ((μ i).re + (k i : ℝ) / 2 - (0 : ℕ) + 1)
  have hc : cut = 0 := by
    unfold cut
    simpa only [Nat.cast_zero, sub_zero] using segmentSuffixCut_above_maximalEnd k μ u i hi
  have h : P cut (segmentSuffixEntries k u i 0).card :=
    hRange hI a m n k π hπ μ u i ht 0 (Nat.zero_le _)
  exact (congrArg₂ P hc (segmentSuffixEntries_card_zero k u i)).mp h

end Langlands.NormalizedIntertwining.Archimedean
