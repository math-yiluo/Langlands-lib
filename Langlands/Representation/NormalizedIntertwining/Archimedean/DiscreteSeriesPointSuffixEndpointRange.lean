import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointBandEndpointRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixChain
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixFinalRange

/-! # The endpoint condition for the final suffix exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private after_prefix_lt after_retained_lt from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixExchange
open private head_after_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixReversal
open private suffixInsertionKey suffixInsertionPosition_lt_iff from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixInsertion
open private SuffixFinalRangeComparison from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixFinalRange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ}

private theorem suffixEntry_afterReversal (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) (j : Fin (k i + 1))
    (horder : Antitone fun p => (segmentParameter k μ (u p)).re) :
    let r := ∑ i, (k i + 1)
    let entry := segmentSuffixEntry k u i
    let head := entry j
    let chosen := segmentSuffixEntries k u i (j.val + 1)
    let level := fun p => (segmentParameter k μ (u p)).re
    let c := segmentSuffixCut level (level head + 1)
    let d := segmentSuffixCut level (level head)
    let after := segmentSuffixInsertionPosition true d chosen head
    chosen.card = k i - j.val ∧
      ∀ h : c + (d - 1 - c) + (chosen.card + 1) ≤ r,
        let R := reverseInterval (c + (d - 1 - c)) (chosen.card + 1) h
        ∀ q : Fin (k i + 1), j ≤ q →
          ((R * after) (entry q)).val = d - 1 + (q.val - j.val) := by
  intro r entry head chosen level c d after
  have hmono : StrictMono entry := strictMono_segmentIndices_of_antitone k μ u horder i
  have hcard : chosen.card = k i - j.val := by
    have hfilter : (Finset.univ.filter fun q : Fin (k i + 1) => j.val + 1 ≤ q.val) =
        Finset.Ioi j := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def, Nat.succ_le_iff]
    change ((Finset.univ.filter _).image entry).card = _
    rw [Finset.card_image_of_injective _ hmono.injective, hfilter, Fin.card_Ioi, Nat.add_sub_cancel]
  refine ⟨hcard, ?_⟩
  intro h R q hq
  have hsmall (p : Fin r) (hp : p ∈ chosen) : level p < level head :=
    segmentSuffixEntries_level_lt k μ u i j p hp
  have hc : c ≤ head.val := by
    apply le_of_not_gt
    intro hh
    have := (lt_segmentSuffixCut_iff horder).mp hh
    linarith
  have hhead : head.val < d := (lt_segmentSuffixCut_iff horder).mpr le_rfl
  have hd : d ≤ r := Finset.sup_le_iff.mpr fun p _ => p.isLt
  have hstart : c + (d - 1 - c) = d - 1 := by omega
  have hend : d - 1 + (chosen.card + 1) = d + chosen.card := by omega
  have hpositions (p : Fin r) (hp : p ∈ chosen) : d ≤ p.val :=
    le_of_not_gt fun hp' => (not_le_of_gt (hsmall p hp)) ((lt_segmentSuffixCut_iff horder).mp hp')
  obtain ⟨_, _, hactive⟩ := discreteSeriesSuffixExchange r level head chosen horder hsmall
  have hmem {p : Fin (k i + 1)} (hp : j < p) : entry p ∈ chosen :=
    Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  have hinterval (p : Fin (k i + 1)) (hp : j ≤ p) :
      d - 1 ≤ (after (entry p)).val ∧ (after (entry p)).val < d + chosen.card := by
    apply (hactive _).mpr
    rcases eq_or_lt_of_le hp with rfl | hp'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hmem hp')
  have hdesc {p p' : Fin (k i + 1)} (hp : j ≤ p) (hpp' : p < p') :
      after (entry p') < after (entry p) := by
    have hp' := hp.trans_lt hpp'
    rcases eq_or_lt_of_le hp with rfl | hp
    · have hlast : (after head).val = d - 1 + chosen.card := head_after_val hd hhead hpositions
      have hlt := (hinterval p' hp'.le).2
      change (after (entry p')).val < d + chosen.card at hlt
      have hle : after (entry p') ≤ after head := by
        change (after (entry p')).val ≤ (after head).val
        omega
      exact lt_of_le_of_ne hle fun e => (ne_of_gt hp') (hmono.injective (after.injective e))
    · have hn : entry p ≠ head := fun e => (ne_of_gt hp) (hmono.injective e)
      have hn' : entry p' ≠ head := fun e => (ne_of_gt hp') (hmono.injective e)
      change segmentSuffixInsertionPosition true d chosen head (entry p') <
        segmentSuffixInsertionPosition true d chosen head (entry p)
      rw [suffixInsertionPosition_lt_iff]
      simp only [suffixInsertionKey, hn, hn', ite_false, not_lt_of_ge (hpositions _ (hmem hp)),
        not_lt_of_ge (hpositions _ (hmem hp')), hmem hp, hmem hp', ite_true]
      have hlt : (entry p).val < (entry p').val := hmono hpp'
      have hbound := (entry p').isLt
      omega
  let index (v : Fin (chosen.card + 1)) : Fin (k i + 1) :=
    ⟨j.val + v.val, by have := v.isLt; have := j.isLt; omega⟩
  let rank (v : Fin (chosen.card + 1)) : Fin (chosen.card + 1) :=
    ⟨d + chosen.card - 1 - (after (entry (index v))).val, by
      have := hinterval (index v) (by change j.val ≤ j.val + v.val; omega)
      omega⟩
  have hrank : StrictMono rank := by
    intro v w hvw
    have hvw' : v.val < w.val := hvw
    have hlt : (after (entry (index w))).val < (after (entry (index v))).val :=
      hdesc (by change j.val ≤ j.val + v.val; omega)
        (by change j.val + v.val < j.val + w.val; omega)
    have hbound := (hinterval (index v) (by change j.val ≤ j.val + v.val; omega)).2
    change d + chosen.card - 1 - (after (entry (index v))).val <
      d + chosen.card - 1 - (after (entry (index w))).val
    omega
  let v : Fin (chosen.card + 1) := ⟨q.val - j.val, by have := q.isLt; omega⟩
  have hv : index v = q := Fin.ext (by
    change j.val + (q.val - j.val) = q.val
    exact Nat.add_sub_of_le hq)
  have hr := congrArg Fin.val (congrFun hrank.eq_id v)
  change d + chosen.card - 1 - (after (entry (index v))).val = q.val - j.val at hr
  rw [hv] at hr
  change (reverseInterval _ _ h (after (entry q))).val = _
  rw [reverseInterval_apply_val, hstart, hend, ite_eq_left (hinterval q hq), hr]

/-- For a canonical suffix of a repeated discrete series block, the endpoint
irreducibility criterion supplies the local range hypothesis of the final exchange. -/
def DiscreteSeriesSuffixEndpointRangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (μ : Fin m → ℂ) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) (j : Fin (k i + 1)),
      let B := segmentShape n k
      let B' := permutedShape B u⁻¹
      let π' := permutedBlocks (B := B) u⁻¹ (segmentBlocks k π)
      let t := permutedParameter (B := B) u⁻¹ (segmentParameter k μ)
      let head : Fin B'.length := segmentSuffixEntry k u i j
      let chosen : Finset (Fin B'.length) := segmentSuffixEntries k u i (j.val + 1)
      let level := fun p => (t p).re
      Antitone level →
      let c := segmentSuffixCut level (level head + 1)
      let d := segmentSuffixCut level (level head)
      let after : Equiv.Perm (Fin B'.length) := segmentSuffixInsertionPosition true d chosen head
      let next : Equiv.Perm (Fin B'.length) := segmentSuffixPosition c (insert head chosen)
      ∃ h : c + (d - 1 - c) + (chosen.card + 1) ≤ B'.length,
        let R := reverseInterval (c + (d - 1 - c)) (chosen.card + 1) h
        let B₀ := permutedShape B' (R * after)
        let π₀ := permutedBlocks (R * after) π'
        let t₀ := permutedParameter (B := B') (R * after) t
        BandSegmentLocalRangeAt S a (B := B₀) π₀ c (d - 1 - c) (chosen.card + 1) h t₀ ∧
          SuffixFinalRangeComparison S a (B := B₀) π₀ t₀ c (d - 1 - c)
            (chosen.card + 1) h (next * after⁻¹)

set_option maxHeartbeats 6000000 in
private theorem suffixEndpointRange {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hBand : DiscreteSeriesBandEndpointRangeFor F S)
    (hFinal : DiscreteSeriesSuffixFinalRangeFor F S) :
    DiscreteSeriesSuffixEndpointRangeFor F S := by
  intro hI a m n k π hπ μ u i j B B' π' t head chosen level horder c d after next
  have hπ' (p : Fin B'.length) : (π' p).IsIrreducibleAdmissible ∧
      ∃ x : ℝ, IsDiscreteSeriesBlock S (π' p) x := by
    change _ ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (segmentBlocks k π (u p)) x
    exact hπ ((segmentPosition k).symm (u p)).1
  have hsmall (p : Fin B'.length) (hp : p ∈ chosen) : level p < level head :=
    segmentSuffixEntries_level_lt k μ u i j p hp
  obtain ⟨h, hcomparison⟩ := hFinal a _ B' π' hπ' t head chosen horder hsmall
  refine ⟨h, ?_⟩
  intro R B₀ π₀ t₀
  refine ⟨?_, hcomparison⟩
  obtain ⟨hcard, hpos⟩ := suffixEntry_afterReversal k μ u i j horder
  have hc : c ≤ head.val := by
    apply le_of_not_gt
    intro hh
    have := (lt_segmentSuffixCut_iff horder).mp hh
    linarith
  have hhead : head.val < d := (lt_segmentSuffixCut_iff horder).mpr le_rfl
  have hd : d ≤ B'.length := Finset.sup_le_iff.mpr fun p _ => p.isLt
  let start := c + (d - 1 - c)
  have hstart : start = d - 1 := by dsimp only [start]; omega
  have hbound : start + (chosen.card + 1) ≤ B₀.length := h
  let b : Fin B₀.length := ⟨start, by omega⟩
  let P := R * after
  have hb : P⁻¹ b = head := by
    apply P.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    apply Fin.ext
    have hp := hpos h j le_rfl
    change (P head).val = d - 1 + (j.val - j.val) at hp
    change start = (P head).val
    omega
  apply hBand hI a _ B₀ π₀ t₀ (fun p => hπ' (P⁻¹ p)) c (d - 1 - c) chosen.card h
  · intro p hp hp'
    change start ≤ p.val at hp
    change p.val < start + (chosen.card + 1) at hp'
    let offset := p.val - start
    let q : Fin (k i + 1) := ⟨j.val + offset, by
      change chosen.card = k i - j.val at hcard
      dsimp only [offset]
      have := j.isLt
      omega⟩
    have hq : j ≤ q := by change j.val ≤ j.val + offset; omega
    have hpq : P (segmentSuffixEntry k u i q) = p := by
      apply Fin.ext
      have hposition := hpos h q hq
      change (P (segmentSuffixEntry k u i q)).val = d - 1 + (j.val + offset - j.val) at hposition
      dsimp only [offset] at hposition
      omega
    have hpLabel : u (P⁻¹ p) = segmentPosition k ⟨i, q⟩ := by
      rw [← hpq, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact u.apply_symm_apply _
    have hbLabel : u (P⁻¹ b) = segmentPosition k ⟨i, j⟩ := by
      rw [hb]
      exact u.apply_symm_apply _
    change B.size (u (P⁻¹ p)) = B.size (u (P⁻¹ b)) ∧
      HEq (segmentBlocks k π (u (P⁻¹ p))) (segmentBlocks k π (u (P⁻¹ b))) ∧
      segmentParameter k μ (u (P⁻¹ p)) = segmentParameter k μ (u (P⁻¹ b)) - (offset : ℂ)
    rw [hpLabel, hbLabel]
    refine ⟨by simp only [B, segmentShape, Equiv.symm_apply_apply], ?_, ?_⟩
    · have hsame {v w : Fin m} (e : v = w) : HEq (π v) (π w) := e ▸ HEq.rfl
      exact hsame (by simp only [Equiv.symm_apply_apply])
    · rw [segmentParameter, segmentParameter, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      change (((k i : ℝ) / 2 - ((j.val + offset : ℕ) : ℝ) : ℝ) : ℂ) + μ i =
        (((k i : ℝ) / 2 - (j.val : ℝ) : ℝ) : ℂ) + μ i - (offset : ℂ)
      push_cast
      ring
  · intro p hp hp'
    change p.val < start at hp'
    let z := P⁻¹ p
    have hfix : (after z).val = p.val := by
      change (after (after.symm (R⁻¹ p))).val = p.val
      rw [after.apply_symm_apply]
      change (reverseInterval start (chosen.card + 1) h p).val = p.val
      rw [reverseInterval_apply_val, ite_eq_right (by omega)]
    have hz₁ : c ≤ z.val := by
      apply le_of_not_gt
      intro hz
      have hh := (after_prefix_lt (chosen := chosen) hc hhead z).mpr hz
      change (after z).val < c at hh
      omega
    have hz₂ := (after_retained_lt (chosen := chosen) hd hhead z).mp
      (show (after z).val < d - 1 by omega)
    change level (P⁻¹ b) ≤ level z ∧ level z < level (P⁻¹ b) + 1
    rw [hb]
    exact segmentSuffixStep_between horder hz₁ hz₂.1

/-- The conditional endpoint criterion for the final suffix exchange over ℝ and ℂ. -/
def DiscreteSeriesSuffixEndpointRangeStatement : Prop :=
  DiscreteSeriesSuffixEndpointRangeFor ℝ realParameterSystem ∧
    DiscreteSeriesSuffixEndpointRangeFor ℂ complexParameterSystem

theorem discreteSeriesSuffixEndpointRange : DiscreteSeriesSuffixEndpointRangeStatement :=
  ⟨suffixEndpointRange discreteSeriesBandEndpointRange.1 discreteSeriesSuffixFinalRange.1,
    suffixEndpointRange discreteSeriesBandEndpointRange.2 discreteSeriesSuffixFinalRange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
