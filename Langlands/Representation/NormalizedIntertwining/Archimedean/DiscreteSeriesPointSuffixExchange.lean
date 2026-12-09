import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixReversal

/-! # The final exchange in a suffix insertion -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear
open private suffixInsertionKey suffixInsertionPosition_lt_iff suffix_move_out_iff from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixInsertion
open private predecessors card_predecessors position_lt_card_iff suffixPrefix mem_suffixPrefix
  card_suffixPrefix position_prefix_or_suffix_lt head_after_val chosen_after_val outside_after_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixReversal

variable {r : ℕ}

private def exchangeIntervalsFun (start left right : ℕ) (h : start + left + right ≤ r) (j : Fin r) :
    Fin r :=
  if hleft : start ≤ j.val ∧ j.val < start + left then
    ⟨j.val + right, by omega⟩
  else if hright : start + left ≤ j.val ∧ j.val < start + left + right then
    ⟨j.val - left, by omega⟩
  else j

private theorem exchangeIntervalsFun_inverse (start left right : ℕ) (h : start + left + right ≤ r)
    (j : Fin r) :
    exchangeIntervalsFun start right left (by omega) (exchangeIntervalsFun start left right h j) = j := by
  apply Fin.ext
  by_cases hleft : start ≤ j.val ∧ j.val < start + left
  · have hnot : ¬ (start ≤ j.val + right ∧ j.val + right < start + right) := by omega
    have hnext : start + right ≤ j.val + right ∧ j.val + right < start + right + left := by omega
    simp only [exchangeIntervalsFun, dite_eq_left hleft, Fin.val_mk, dite_eq_right hnot, dite_eq_left hnext,
      Nat.add_sub_cancel]
  by_cases hright : start + left ≤ j.val ∧ j.val < start + left + right
  · have hnext : start ≤ j.val - left ∧ j.val - left < start + right := by omega
    simp only [exchangeIntervalsFun, dite_eq_right hleft, dite_eq_left hright, Fin.val_mk, dite_eq_left hnext,
      Nat.sub_add_cancel (by omega : left ≤ j.val)]
  have hleft' : ¬ (start ≤ j.val ∧ j.val < start + right) := by omega
  have hright' : ¬ (start + right ≤ j.val ∧ j.val < start + right + left) := by omega
  simp only [exchangeIntervalsFun, dite_eq_right hleft, dite_eq_right hright, dite_eq_right hleft',
    dite_eq_right hright']

/-- Exchange two adjacent intervals of lengths `left` and `right`, preserving
the order within each interval and fixing the other positions. -/
def exchangeAdjacentIntervals (start left right : ℕ) (h : start + left + right ≤ r) :
    Equiv.Perm (Fin r) where
  toFun := exchangeIntervalsFun start left right h
  invFun := exchangeIntervalsFun start right left (by omega)
  left_inv := exchangeIntervalsFun_inverse start left right h
  right_inv := exchangeIntervalsFun_inverse start right left (by omega)

theorem exchangeAdjacentIntervals_apply_val (start left right : ℕ) (h : start + left + right ≤ r)
    (j : Fin r) :
    (exchangeAdjacentIntervals start left right h j).val =
      if start ≤ j.val ∧ j.val < start + left then j.val + right
      else if start + left ≤ j.val ∧ j.val < start + left + right then j.val - left
      else j.val := by
  simp only [exchangeAdjacentIntervals, Equiv.coe_fn_mk, exchangeIntervalsFun]
  split_ifs <;> rfl

theorem exchangeAdjacentIntervals_split (start left right : ℕ) (h : start + (left + 1) + right ≤ r) :
    exchangeAdjacentIntervals start (left + 1) right h =
      exchangeAdjacentIntervals start left right (by omega) *
        exchangeAdjacentIntervals (start + left) 1 right (by omega) := by
  ext j
  change (exchangeAdjacentIntervals start (left + 1) right h j).val =
    (exchangeAdjacentIntervals start left right (by omega)
      (exchangeAdjacentIntervals (start + left) 1 right (by omega) j)).val
  rw [exchangeAdjacentIntervals_apply_val, exchangeAdjacentIntervals_apply_val,
    exchangeAdjacentIntervals_apply_val]
  split_ifs <;> omega

theorem exchangeAdjacentIntervals_reversal (start left right : ℕ) (h : start + left + right ≤ r) :
    reverseInterval start right (by omega) * exchangeAdjacentIntervals start left right h =
      exchangeAdjacentIntervals start left right h * reverseInterval (start + left) right h := by
  ext j
  change (reverseInterval start right (by omega) (exchangeAdjacentIntervals start left right h j)).val =
    (exchangeAdjacentIntervals start left right h (reverseInterval (start + left) right h j)).val
  rw [reverseInterval_apply_val, exchangeAdjacentIntervals_apply_val,
    exchangeAdjacentIntervals_apply_val, reverseInterval_apply_val]
  split_ifs <;> omega

private theorem exchangeAdjacentIntervals_inversions (start left right : ℕ)
    (h : start + left + right ≤ r) (p q : Fin r) :
    (p, q) ∈ permutationInversions r (exchangeAdjacentIntervals start left right h) ↔
      (start ≤ p.val ∧ p.val < start + left) ∧
        (start + left ≤ q.val ∧ q.val < start + left + right) := by
  rw [mem_permutationInversions_iff]
  simp only [Fin.lt_def, exchangeAdjacentIntervals_apply_val]
  split_ifs <;> omega

private theorem perm_eq_of_inversions {σ τ : Equiv.Perm (Fin r)}
    (h : ∀ p q, (p, q) ∈ permutationInversions r σ ↔ (p, q) ∈ permutationInversions r τ) :
    σ = τ := by
  ext p
  rw [← card_predecessors, ← card_predecessors τ]
  congr 1
  ext q
  simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · simpa only [mem_permutationInversions_iff, and_iff_right hpq] using h p q
  · simp
  · have hinv := h q p
    simp only [mem_permutationInversions_iff, and_iff_right hqp] at hinv
    simpa [not_lt, le_iff_lt_or_eq, ne_of_lt hqp] using not_congr hinv

variable {c d : ℕ} {head : Fin r} {chosen : Finset (Fin r)}

private theorem after_prefix_lt (hc : c ≤ head.val) (hh : head.val < d) (p : Fin r) :
    (segmentSuffixInsertionPosition true d chosen head p).val < c ↔ p.val < c := by
  let σ := segmentSuffixInsertionPosition true d chosen head
  have hsep : ∀ i ∈ suffixPrefix c, ∀ j ∉ suffixPrefix c, σ i < σ j := by
    intro i hi j hj
    have hi' := mem_suffixPrefix.mp hi
    have hj' := not_lt.mp (mt mem_suffixPrefix.mpr hj)
    have hid : i.val < d := by omega
    have hin : i ≠ head := fun e => (not_lt_of_ge hc) (e ▸ hi')
    change segmentSuffixInsertionPosition true d chosen head i <
      segmentSuffixInsertionPosition true d chosen head j
    rw [suffixInsertionPosition_lt_iff]
    have hiR := i.isLt
    simp only [suffixInsertionKey, hin, hid, ite_false, ite_true]
    split_ifs <;> omega
  have hc' : c ≤ r := by have := head.isLt; omega
  simpa only [card_suffixPrefix c hc', mem_suffixPrefix] using position_lt_card_iff σ (suffixPrefix c) hsep p

private theorem after_retained_lt (hd : d ≤ r) (hh : head.val < d) (p : Fin r) :
    (segmentSuffixInsertionPosition true d chosen head p).val < d - 1 ↔ p.val < d ∧ p ≠ head := by
  let σ := segmentSuffixInsertionPosition true d chosen head
  let A := (suffixPrefix d).erase head
  have hsep : ∀ i ∈ A, ∀ j ∉ A, σ i < σ j := by
    intro i hi j hj
    have ⟨hin, hid⟩ := Finset.mem_erase.mp hi
    have hi' := mem_suffixPrefix.mp hid
    have hj' : ¬ (j ≠ head ∧ j.val < d) := by
      simpa only [A, Finset.mem_erase, mem_suffixPrefix] using hj
    change segmentSuffixInsertionPosition true d chosen head i <
      segmentSuffixInsertionPosition true d chosen head j
    rw [suffixInsertionPosition_lt_iff]
    have hiR := i.isLt
    have hjR := j.isLt
    simp only [suffixInsertionKey, hin, hi', ite_false, ite_true]
    split_ifs <;> omega
  simpa only [A, Finset.card_erase_of_mem (mem_suffixPrefix.mpr hh), card_suffixPrefix d hd,
    Finset.mem_erase, mem_suffixPrefix, and_comm] using position_lt_card_iff σ A hsep p

private theorem after_union_lt (hd : d ≤ r) (hh : head.val < d)
    (hchosen : ∀ j ∈ chosen, d ≤ j.val) (p : Fin r) :
    (segmentSuffixInsertionPosition true d chosen head p).val < d + chosen.card ↔
      p.val < d ∨ p ∈ chosen := by
  by_cases hp : p = head
  · subst p
    rw [head_after_val hd hh hchosen]
    simp [hh]
    omega
  by_cases hpc : p ∈ chosen
  · have hpos := (position_prefix_or_suffix_lt hd hh hchosen p).mpr (Or.inr hpc)
    rw [chosen_after_val hh hchosen hpc] at hpos
    exact iff_of_true (by omega) (Or.inr hpc)
  rw [outside_after_val hp hpc, position_prefix_or_suffix_lt hd hh hchosen]

private theorem after_enlarged_iff (hd : d ≤ r) (hh : head.val < d)
    (hchosen : ∀ j ∈ chosen, d ≤ j.val) (p : Fin r) :
    d - 1 ≤ (segmentSuffixInsertionPosition true d chosen head p).val ∧
      (segmentSuffixInsertionPosition true d chosen head p).val < d + chosen.card ↔ p ∈ insert head chosen := by
  rw [← not_lt, after_retained_lt hd hh, after_union_lt hd hh hchosen, Finset.mem_insert]
  by_cases hp : p = head
  · subst p
    simp [hh]
  by_cases hpc : p ∈ chosen
  · simp [hp, hpc, not_lt_of_ge (hchosen p hpc)]
  simp [hp, hpc]

/-- The final suffix exchange moves the enlarged segment to the front of the
unit band, preserving the order of the segment and of the band. -/
def DiscreteSeriesSuffixExchangeStatement : Prop :=
  ∀ (r : ℕ) (level : Fin r → ℝ) (head : Fin r) (chosen : Finset (Fin r)),
    Antitone level → (∀ j ∈ chosen, level j < level head) →
    let c := segmentSuffixCut level (level head + 1)
    let d := segmentSuffixCut level (level head)
    let after := segmentSuffixInsertionPosition true d chosen head
    let next := segmentSuffixPosition c (insert head chosen)
    ∃ h : c + (d - 1 - c) + (chosen.card + 1) ≤ r,
      next * after⁻¹ = exchangeAdjacentIntervals c (d - 1 - c) (chosen.card + 1) h ∧
        ∀ p, d - 1 ≤ (after p).val ∧ (after p).val < d + chosen.card ↔ p ∈ insert head chosen

theorem discreteSeriesSuffixExchange : DiscreteSeriesSuffixExchangeStatement := by
  intro r level head chosen hlevel hchosen c d after next
  have hc : c ≤ head.val := by
    apply le_of_not_gt
    intro h
    have := (lt_segmentSuffixCut_iff hlevel).mp h
    linarith
  have hh : head.val < d := (lt_segmentSuffixCut_iff hlevel).mpr le_rfl
  have hd : d ≤ r := Finset.sup_le_iff.mpr fun i _ => i.isLt
  have hchosen' (j : Fin r) (hj : j ∈ chosen) : d ≤ j.val :=
    le_of_not_gt fun h => (not_le_of_gt (hchosen j hj)) ((lt_segmentSuffixCut_iff hlevel).mp h)
  obtain ⟨hsum, _⟩ := discreteSeriesSuffixReversal r d chosen head hh hd hchosen'
  refine ⟨by omega, ?_, after_enlarged_iff hd hh hchosen'⟩
  apply perm_eq_of_inversions
  intro i j
  obtain ⟨p, rfl⟩ := after.surjective i
  obtain ⟨q, rfl⟩ := after.surjective j
  rw [mem_permutationInversions_iff]
  change (after p < after q ∧ (next * after⁻¹) (after q) < (next * after⁻¹) (after p)) ↔ _
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  change (segmentSuffixInsertionPosition true d chosen head p <
    segmentSuffixInsertionPosition true d chosen head q ∧
    segmentSuffixPosition c (insert head chosen) q < segmentSuffixPosition c (insert head chosen) p) ↔ _
  rw [suffix_move_out_iff chosen head p q hc hh hchosen', exchangeAdjacentIntervals_inversions]
  have hstart : c + (d - 1 - c) = d - 1 := by omega
  have hend : d - 1 + (chosen.card + 1) = d + chosen.card := by omega
  have hpfx : c ≤ (after p).val ↔ c ≤ p.val := by
    simpa only [not_lt] using not_congr (after_prefix_lt (chosen := chosen) hc hh p)
  rw [hstart, hend, after_enlarged_iff hd hh hchosen', hpfx, after_retained_lt hd hh]
  tauto

end Langlands.NormalizedIntertwining.Archimedean
