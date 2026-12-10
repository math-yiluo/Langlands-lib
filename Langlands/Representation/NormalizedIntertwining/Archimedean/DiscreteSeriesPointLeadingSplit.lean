import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingSegment
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixReversal

/-! # The leading segment and the decreasing remainder -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear
open private segmentPosition_zero_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingSegment

variable {m : ℕ}

/-- The two intervals of fine positions, for the first segment and for the remaining segments. -/
def leadingSegmentPositions (k : Fin (m + 1) → ℕ) :
    Fin (k 0 + 1) ⊕ Fin (∑ i : Fin m, (k i.succ + 1)) ≃ Fin (∑ i, (k i + 1)) :=
  finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ (fun i => k i + 1)).symm)

@[simp]
theorem leadingSegmentPositions_inl (k : Fin (m + 1) → ℕ) (j : Fin (k 0 + 1)) :
    leadingSegmentPositions k (.inl j) = segmentPosition k ⟨0, j⟩ := by
  apply Fin.ext
  rw [segmentPosition_zero_val]
  rfl

private theorem segmentPosition_succ_val (k : Fin (m + 1) → ℕ) (i : Fin m)
    (j : Fin (k i.succ + 1)) :
    (segmentPosition k ⟨i.succ, j⟩).val = (k 0 + 1) + (segmentPosition (k ∘ Fin.succ) ⟨i, j⟩).val := by
  simp only [segmentPosition, finSigmaFinEquiv_apply, Fin.val_succ, Fin.sum_univ_succ,
    Function.comp_apply, ← Nat.add_assoc]
  rfl

@[simp]
theorem leadingSegmentPositions_inr (k : Fin (m + 1) → ℕ) (i : Fin m) (j : Fin (k i.succ + 1)) :
    leadingSegmentPositions k (.inr (segmentPosition (k ∘ Fin.succ) ⟨i, j⟩)) =
      segmentPosition k ⟨i.succ, j⟩ := by
  apply Fin.ext
  rw [segmentPosition_succ_val]
  rfl

@[simp]
theorem segmentParameter_leadingTail (k : Fin (m + 1) → ℕ) (μ : Fin (m + 1) → ℂ)
    (j : Fin (∑ i : Fin m, (k i.succ + 1))) :
    segmentParameter k μ (leadingSegmentPositions k (.inr j)) =
      segmentParameter (k ∘ Fin.succ) (μ ∘ Fin.succ) j := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition (k ∘ Fin.succ)).surjective j
  rw [leadingSegmentPositions_inr]
  unfold segmentParameter
  rw [(segmentPosition k).symm_apply_apply, (segmentPosition (k ∘ Fin.succ)).symm_apply_apply]
  rfl

/-- In the leading and remaining intervals, segment reversal acts separately. -/
theorem segmentReversal_leadingSplit (k : Fin (m + 1) → ℕ) :
    segmentReversal k = (leadingSegmentPositions k).permCongr
      (Fin.revPerm.sumCongr (segmentReversal (k ∘ Fin.succ))) := by
  apply Equiv.ext
  intro j
  obtain ⟨a | b, rfl⟩ := (leadingSegmentPositions k).surjective j
  · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp only [Equiv.sumCongr_apply, Sum.map_inl,
      leadingSegmentPositions_inl, segmentReversal_position, Fin.revPerm_apply]
  · obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition (k ∘ Fin.succ)).surjective b
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp only [Equiv.sumCongr_apply, Sum.map_inr,
      leadingSegmentPositions_inr, segmentReversal_position]

private theorem perm_sum_of_fixes_inl {α β γ : Type} (e : α ⊕ β ≃ γ) (p : Equiv.Perm γ)
    (hfix : ∀ a, p (e (.inl a)) = e (.inl a)) :
    ∃ q : Equiv.Perm β, p = e.permCongr ((1 : Equiv.Perm α).sumCongr q) := by
  have hex (b : β) : ∃ c : β, e (.inr c) = p (e (.inr b)) := by
    obtain ⟨a | c, ha⟩ := e.surjective (p (e (.inr b)))
    · rw [← hfix a] at ha
      have h : (Sum.inl a : α ⊕ β) = Sum.inr b := e.injective (p.injective ha)
      cases h
    · exact ⟨c, ha⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro b c h
    have he := (hf b).symm.trans ((congrArg (fun x => e (.inr x)) h).trans (hf c))
    exact Sum.inr.inj (e.injective (p.injective he))
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨c, hc⟩ := p.surjective (e (.inr b))
    obtain ⟨a | c, rfl⟩ := e.surjective c
    · have h : (Sum.inl a : α ⊕ β) = Sum.inr b := e.injective ((hfix a).symm.trans hc)
      cases h
    · exact ⟨c, Sum.inr.inj (e.injective ((hf c).trans hc))⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  apply Equiv.ext
  intro j
  obtain ⟨a | b, rfl⟩ := e.surjective j
  · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change p (e (.inl a)) = e (.inl a)
    exact hfix a
  · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change p (e (.inr b)) = e (.inr (f b))
    exact (hf b).symm

/-- Undoing the reversal of the extracted leading segment makes its source
order canonical, and leaves the remaining segments in a decreasing fine order. -/
def DiscreteSeriesLeadingSegmentSplitStatement : Prop :=
  ∀ (m : ℕ) (k : Fin (m + 1) → ℕ) (μ : Fin (m + 1) → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    (∀ i, (μ i).re + (k i : ℝ) / 2 ≤ (μ 0).re + (k 0 : ℝ) / 2) →
    Antitone (fun j => (segmentParameter k μ (u j)).re) →
    ∀ h : 0 + (k 0 + 1) ≤ ∑ i, (k i + 1),
      let e := segmentSuffixStage k μ u 0 0
      let R := reverseInterval 0 (k 0 + 1) h
      let v := segmentLeadingRemainder k μ u
      ∃ q : Equiv.Perm (Fin (∑ i : Fin m, (k i.succ + 1))),
        u * (R * e)⁻¹ = (leadingSegmentPositions k).permCongr
          ((1 : Equiv.Perm (Fin (k 0 + 1))).sumCongr q) ∧
        Antitone (fun j => (segmentParameter (k ∘ Fin.succ) (μ ∘ Fin.succ) (q j)).re) ∧
        v * R = (leadingSegmentPositions k).permCongr
          (Fin.revPerm.sumCongr (segmentReversal (fun i : Fin m => k i.succ) * q))

set_option maxHeartbeats 1300000 in
theorem discreteSeries_leadingSegmentSplit : DiscreteSeriesLeadingSegmentSplitStatement := by
  intro m k μ u hmax ht h e R v
  let w := segmentReversal k
  let E := leadingSegmentPositions k
  let s := u * (R * e)⁻¹
  let C := Finset.univ.image (segmentSuffixEntry k u 0)
  have he : e = segmentSuffixPosition 0 C := segmentSuffixStage_zero k μ u 0 hmax
  have hv := (discreteSeries_leadingSegmentRemainder m k μ u hmax ht).1
  have hRinv : R⁻¹ = R := rfl
  have hproduct : w * s = v * R := by
    dsimp only [s, v, segmentLeadingRemainder, w]
    rw [mul_inv_rev, hRinv, ← mul_assoc, ← mul_assoc]
  have hfront (j : Fin (k 0 + 1)) : (E (.inl j)).val = j.val := rfl
  have htail (j : Fin (∑ i : Fin m, (k i.succ + 1))) :
      (E (.inr j)).val = k 0 + 1 + j.val := rfl
  have hRhead (j : Fin (k 0 + 1)) : R (E (.inl j)) = E (.inl j.rev) := by
    apply Fin.ext
    rw [reverseInterval_apply_val, hfront, ite_eq_left (by omega), hfront]
    simp [Fin.val_rev]
  have hRtail (j : Fin (∑ i : Fin m, (k i.succ + 1))) : R (E (.inr j)) = E (.inr j) := by
    apply Fin.ext
    rw [reverseInterval_apply_val, htail, ite_eq_right (by omega)]
  have hWhead (j : Fin (k 0 + 1)) : w (E (.inl j)) = E (.inl j.rev) := by
    simp [w, E]
  have hshead (j : Fin (k 0 + 1)) : s (E (.inl j)) = E (.inl j) := by
    apply w.injective
    change (w * s) (E (.inl j)) = w (E (.inl j))
    rw [hproduct, Equiv.Perm.mul_apply, hRhead, hWhead]
    apply hv
    rw [hfront]
    exact j.rev.isLt
  obtain ⟨q, hq⟩ := perm_sum_of_fixes_inl E s hshead
  have hqTail (j : Fin (∑ i : Fin m, (k i.succ + 1))) :
      u (e⁻¹ (E (.inr j))) = E (.inr (q j)) := by
    change (u * e⁻¹) (E (.inr j)) = _
    have hs : s = u * e⁻¹ * R := by simp only [s, mul_inv_rev, hRinv, mul_assoc]
    have heq := congrArg (fun p : Equiv.Perm _ => p (E (.inr j))) hq
    simpa only [hs, Equiv.Perm.mul_apply, hRtail, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr] using heq
  have hx (j : Fin (∑ i : Fin m, (k i.succ + 1))) : e⁻¹ (E (.inr j)) ∉ C := by
    intro hmem
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    have ha' : u (e⁻¹ (E (.inr j))) = E (.inl a) := by
      rw [← ha]
      simp [segmentSuffixEntry, Equiv.Perm.inv_def, E]
    have h : (Sum.inr (q j) : Fin (k 0 + 1) ⊕ Fin (∑ i : Fin m, (k i.succ + 1))) =
        Sum.inl a := E.injective ((hqTail j).symm.trans ha')
    cases h
  refine ⟨q, hq, ?_, ?_⟩
  · intro j j' hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · have hp : E (.inr j) < E (.inr j') := by
        change (E (.inr j)).val < (E (.inr j')).val
        rw [htail, htail]
        exact Nat.add_lt_add_left hj _
      have hs : e⁻¹ (E (.inr j)) < e⁻¹ (E (.inr j')) := by
        have hs' : e (e⁻¹ (E (.inr j))) < e (e⁻¹ (E (.inr j'))) := by
          simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hp
        have horder := segmentSuffixPosition_zero_lt_iff C (e⁻¹ (E (.inr j))) (e⁻¹ (E (.inr j')))
        rw [← he] at horder
        simpa only [hx, false_and, not_false_eq_true, true_and, false_or] using horder.mp hs'
      simpa only [hqTail, E, segmentParameter_leadingTail] using ht hs.le
    · exact le_rfl
  · rw [← hproduct, hq, show w = _ from segmentReversal_leadingSplit k]
    change E.permCongr _ * E.permCongr _ = E.permCongr _
    rw [← Equiv.permCongr_mul, Equiv.Perm.sumCongr_mul, mul_one]
    rfl

end Langlands.NormalizedIntertwining.Archimedean
