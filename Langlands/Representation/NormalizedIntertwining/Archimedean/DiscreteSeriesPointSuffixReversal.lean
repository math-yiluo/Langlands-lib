import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixInsertion

/-! # Reversals of the contiguous intervals in a suffix insertion -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open private segmentSuffixKey segmentSuffixPosition_lt_iff from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffix
open private suffixInsertionKey suffixInsertionPosition_lt_iff from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixInsertion

variable {r : ℕ}

private def reverseIntervalFun (start len : ℕ) (h : start + len ≤ r) (j : Fin r) : Fin r :=
  if hj : start ≤ j.val ∧ j.val < start + len then
    ⟨start + (start + len - 1 - j.val), by omega⟩
  else j

/-- Reverse the positions from `start` up to `start + len`, fixing all other positions. -/
def reverseInterval (start len : ℕ) (h : start + len ≤ r) : Equiv.Perm (Fin r) := by
  have inv : Function.Involutive (reverseIntervalFun start len h) := by
    intro j
    by_cases hj : start ≤ j.val ∧ j.val < start + len
    · have hrev : start ≤ start + (start + len - 1 - j.val) ∧
          start + (start + len - 1 - j.val) < start + len := by omega
      simp only [reverseIntervalFun, dite_eq_left hj, dite_eq_left hrev]
      exact Fin.ext (by dsimp; omega)
    · simp [reverseIntervalFun, hj]
  exact ⟨_, _, inv, inv⟩

theorem reverseInterval_apply_val (start len : ℕ) (h : start + len ≤ r) (j : Fin r) :
    (reverseInterval start len h j).val =
      if start ≤ j.val ∧ j.val < start + len then start + (start + len - 1 - j.val) else j.val := by
  by_cases hj : start ≤ j.val ∧ j.val < start + len <;>
    simp [reverseInterval, reverseIntervalFun, hj]

private def predecessors (σ : Equiv.Perm (Fin r)) (p : Fin r) : Finset (Fin r) :=
  Finset.univ.filter fun q => σ q < σ p

private theorem card_predecessors (σ : Equiv.Perm (Fin r)) (p : Fin r) :
    (predecessors σ p).card = (σ p).val := by
  rw [← Fin.card_Iio, ← Finset.card_map (f := σ.toEmbedding)]
  congr 1
  ext z
  obtain ⟨q, rfl⟩ := σ.surjective z
  simp [predecessors]

private theorem position_lt_card_iff (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r))
    (hsep : ∀ p ∈ S, ∀ q ∉ S, σ p < σ q) (p : Fin r) :
    (σ p).val < S.card ↔ p ∈ S := by
  rw [← card_predecessors]
  constructor
  · intro h
    by_contra hp
    exact (not_le_of_gt h) (Finset.card_le_card fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep q hq p hp⟩)
  · intro hp
    have hsub : predecessors σ p ⊆ S := by
      intro q hq
      by_contra hq'
      exact (lt_asymm (hsep p hp q hq')) (Finset.mem_filter.mp hq).2
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
    intro he
    have hp' : p ∈ predecessors σ p := he ▸ hp
    exact (lt_irrefl _) (Finset.mem_filter.mp hp').2

private def suffixPrefix (cut : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun q => q.val < cut

@[simp] private theorem mem_suffixPrefix {cut : ℕ} {q : Fin r} :
    q ∈ suffixPrefix cut ↔ q.val < cut := by simp [suffixPrefix]

private theorem card_suffixPrefix (cut : ℕ) (hc : cut ≤ r) :
    (suffixPrefix (r := r) cut).card = cut := by
  obtain h | he := hc.lt_or_eq
  · have he : suffixPrefix (r := r) cut = Finset.Iio ⟨cut, h⟩ := by
      ext q
      simp only [mem_suffixPrefix, Finset.mem_Iio, Fin.lt_def]
    rw [he, Fin.card_Iio]
  · subst cut
    rw [show suffixPrefix (r := r) r = Finset.univ by ext q; simp [q.isLt]]
    simp

variable {cut : ℕ} {chosen : Finset (Fin r)} {head : Fin r}

private theorem prefix_disjoint (hchosen : ∀ j ∈ chosen, cut ≤ j.val) :
    Disjoint (suffixPrefix cut) chosen :=
  Finset.disjoint_left.mpr fun j hj hj' => (not_lt_of_ge (hchosen j hj')) (mem_suffixPrefix.mp hj)

private theorem position_prefix_lt (hc : cut ≤ r) (hhead : head.val < cut)
    (p : Fin r) :
    (segmentSuffixInsertionPosition false cut chosen head p).val < cut ↔ p.val < cut := by
  let σ := segmentSuffixInsertionPosition false cut chosen head
  have hsep : ∀ i ∈ suffixPrefix cut, ∀ j ∉ suffixPrefix cut, σ i < σ j := by
    intro i hi j hj
    have hi' := mem_suffixPrefix.mp hi
    have hj' := mt mem_suffixPrefix.mpr hj
    have hne : j ≠ head := fun e => hj' (e ▸ hhead)
    have hiR := i.isLt
    have hjR := j.isLt
    dsimp only [σ]
    rw [suffixInsertionPosition_lt_iff]
    simp only [suffixInsertionKey, hne, hi', hj', ite_false, ite_true, Bool.false_eq_true]
    split_ifs <;> omega
  simpa only [card_suffixPrefix cut hc, mem_suffixPrefix] using
    (position_lt_card_iff σ (suffixPrefix cut) hsep p)

private theorem position_prefix_or_suffix_lt (hc : cut ≤ r) (hhead : head.val < cut)
    (hchosen : ∀ j ∈ chosen, cut ≤ j.val) (p : Fin r) :
    (segmentSuffixInsertionPosition false cut chosen head p).val < cut + chosen.card ↔
      p.val < cut ∨ p ∈ chosen := by
  let σ := segmentSuffixInsertionPosition false cut chosen head
  have hsep : ∀ i ∈ suffixPrefix cut ∪ chosen, ∀ j ∉ suffixPrefix cut ∪ chosen, σ i < σ j := by
    intro i hi j hj
    have hj' : ¬ j.val < cut := fun h => hj (Finset.mem_union_left _ (mem_suffixPrefix.mpr h))
    have hj'' : j ∉ chosen := fun h => hj (Finset.mem_union_right _ h)
    have hne : j ≠ head := fun e => hj' (e ▸ hhead)
    have hiR := i.isLt
    dsimp only [σ]
    rw [suffixInsertionPosition_lt_iff]
    obtain hi | hi := Finset.mem_union.mp hi
    · have hi' := mem_suffixPrefix.mp hi
      simp only [suffixInsertionKey, hne, hi', hj', hj'', ite_false, ite_true, Bool.false_eq_true]
      split_ifs <;> omega
    · have hi' := hchosen i hi
      have hne' : i ≠ head := fun e => (not_lt_of_ge (e ▸ hi')) hhead
      simp [suffixInsertionKey, hne, hne', not_lt_of_ge hi', hj', hj'', hi]
      omega
  simpa only [Finset.card_union_of_disjoint (prefix_disjoint hchosen), card_suffixPrefix cut hc,
    Finset.mem_union, mem_suffixPrefix] using
    (position_lt_card_iff σ (suffixPrefix cut ∪ chosen) hsep p)

private theorem head_before_val (hc : cut ≤ r) (hhead : head.val < cut) :
    (segmentSuffixInsertionPosition false cut chosen head head).val = cut - 1 := by
  let σ := segmentSuffixInsertionPosition false cut chosen head
  have hset : predecessors σ head = (suffixPrefix cut).erase head := by
    ext q
    simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      mem_suffixPrefix, σ, suffixInsertionPosition_lt_iff]
    have hq := q.isLt
    by_cases h : q = head <;> simp [suffixInsertionKey, h]
    split_ifs <;> omega
  rw [← card_predecessors σ head, hset, Finset.card_erase_of_mem (mem_suffixPrefix.mpr hhead),
    card_suffixPrefix cut hc]

private theorem head_after_val (hc : cut ≤ r) (hhead : head.val < cut)
    (hchosen : ∀ j ∈ chosen, cut ≤ j.val) :
    (segmentSuffixInsertionPosition true cut chosen head head).val = cut - 1 + chosen.card := by
  let σ := segmentSuffixInsertionPosition true cut chosen head
  have hset : predecessors σ head = (suffixPrefix cut).erase head ∪ chosen := by
    ext q
    simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_erase, mem_suffixPrefix, σ, suffixInsertionPosition_lt_iff]
    have hq := q.isLt
    have hn : head ∉ chosen := fun h => (not_lt_of_ge (hchosen head h)) hhead
    by_cases h : q = head
    · subst q
      simp [hn]
    · by_cases hqcut : q.val < cut <;> by_cases hqc : q ∈ chosen <;>
        simp [suffixInsertionKey, h, hqcut, hqc] <;> omega
  have hd : Disjoint ((suffixPrefix cut).erase head) chosen :=
    (prefix_disjoint hchosen).mono_left (Finset.erase_subset _ _)
  rw [← card_predecessors σ head, hset, Finset.card_union_of_disjoint hd,
    Finset.card_erase_of_mem (mem_suffixPrefix.mpr hhead), card_suffixPrefix cut hc]

private theorem chosen_after_val (hhead : head.val < cut)
    (hchosen : ∀ j ∈ chosen, cut ≤ j.val) {p : Fin r} (hp : p ∈ chosen) :
    (segmentSuffixInsertionPosition false cut chosen head p).val =
      (segmentSuffixInsertionPosition true cut chosen head p).val + 1 := by
  let σ := segmentSuffixInsertionPosition false cut chosen head
  let τ := segmentSuffixInsertionPosition true cut chosen head
  have hp' := hchosen p hp
  have hne : p ≠ head := fun e => (not_lt_of_ge (e ▸ hp')) hhead
  have hpR := p.isLt
  have hset : predecessors σ p = insert head (predecessors τ p) := by
    ext q
    simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      σ, τ, suffixInsertionPosition_lt_iff]
    by_cases h : q = head
    · subst q
      simp [suffixInsertionKey, hne, hp, not_lt_of_ge hp']
      omega
    · simp [suffixInsertionKey, h, hne, not_lt_of_ge hp', hp]
  have hn : head ∉ predecessors τ p := by
    simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and, τ,
      suffixInsertionPosition_lt_iff, suffixInsertionKey, hne, not_lt_of_ge hp', hp, ite_true,
      ite_false]
    omega
  rw [← card_predecessors σ p, ← card_predecessors τ p, hset, Finset.card_insert_of_notMem hn]

private theorem outside_after_val {p : Fin r} (hp : p ≠ head) (hpc : p ∉ chosen) :
    segmentSuffixInsertionPosition true cut chosen head p =
      segmentSuffixInsertionPosition false cut chosen head p := by
  apply Fin.ext
  rw [← card_predecessors, ← card_predecessors (segmentSuffixInsertionPosition false cut chosen head)]
  congr 1
  ext q
  simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and, suffixInsertionPosition_lt_iff]
  have hpR := p.isLt
  by_cases h : q = head
  · subst q
    simp [suffixInsertionKey, hp, hpc]
    split_ifs <;> omega
  · simp [suffixInsertionKey, hp, hpc, h]

private theorem outside_prefix_old_eq_before (hhead : head.val < cut)
    {p : Fin r} (hp : cut ≤ p.val) :
    segmentSuffixPosition cut chosen p = segmentSuffixInsertionPosition false cut chosen head p := by
  apply Fin.ext
  rw [← card_predecessors, ← card_predecessors (segmentSuffixInsertionPosition false cut chosen head)]
  congr 1
  ext q
  simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and,
    segmentSuffixPosition_lt_iff, suffixInsertionPosition_lt_iff]
  have hpR := p.isLt
  have hqR := q.isLt
  have hne : p ≠ head := fun he => (not_lt_of_ge (he ▸ hp)) hhead
  by_cases h : q = head
  · subst q
    simp [suffixInsertionKey, segmentSuffixKey, hne, hhead, not_lt_of_ge hp]
    split_ifs <;> omega
  · simp [suffixInsertionKey, segmentSuffixKey, h, hne, not_lt_of_ge hp]
    split_ifs <;> omega

private theorem reverseInterval_commute_of_fixed (start len : ℕ) (h : start + len ≤ r)
    (σ : Equiv.Perm (Fin r)) (hfix : ∀ j : Fin r, start ≤ j.val → j.val < start + len → σ j = j) :
    σ * reverseInterval start len h = reverseInterval start len h * σ := by
  apply Equiv.ext
  intro j
  change σ (reverseInterval start len h j) = reverseInterval start len h (σ j)
  by_cases hj : start ≤ j.val ∧ j.val < start + len
  · rw [hfix j hj.1 hj.2]
    apply hfix
    · rw [reverseInterval_apply_val, ite_eq_left hj]
      omega
    · rw [reverseInterval_apply_val, ite_eq_left hj]
      omega
  · have hσj : ¬ (start ≤ (σ j).val ∧ (σ j).val < start + len) := by
      intro hmem
      have he := σ.injective (hfix (σ j) hmem.1 hmem.2)
      exact hj (he ▸ hmem)
    have hid (z : Fin r) (hz : ¬ (start ≤ z.val ∧ z.val < start + len)) :
        reverseInterval start len h z = z := Fin.ext (by rw [reverseInterval_apply_val, ite_eq_right hz])
    rw [hid j hj, hid (σ j) hσj]

set_option maxHeartbeats 1500000 in
/-- The old suffix occupies a contiguous interval. Its reversal commutes with the prefix
exchange. Composing it with the enlarged interval reversal moves the head to the end. -/
def DiscreteSeriesSuffixReversalStatement : Prop :=
  ∀ (r cut : ℕ) (chosen : Finset (Fin r)) (head : Fin r),
    ∀ (_hhead : head.val < cut), cut ≤ r → (∀ j ∈ chosen, cut ≤ j.val) →
    ∃ h : cut + chosen.card ≤ r,
      let R := reverseInterval cut chosen.card h
      let W := reverseInterval (cut - 1) (chosen.card + 1) (by omega : cut - 1 + (chosen.card + 1) ≤ r)
      let old := segmentSuffixPosition cut chosen
      let σ := segmentSuffixInsertionPosition false cut chosen head
      let τ := segmentSuffixInsertionPosition true cut chosen head
      let U := σ * old⁻¹
      (∀ j, cut ≤ (σ j).val ∧ (σ j).val < cut + chosen.card ↔ j ∈ chosen) ∧
      U * R = R * U ∧ τ = W * R * σ

set_option maxHeartbeats 1500000 in
theorem discreteSeriesSuffixReversal : DiscreteSeriesSuffixReversalStatement := by
  intro r cut chosen head hhead hc hchosen
  have hsum : cut + chosen.card ≤ r := by
    have h := Finset.card_le_univ (suffixPrefix cut ∪ chosen)
    simpa [Finset.card_union_of_disjoint (prefix_disjoint hchosen), card_suffixPrefix cut hc] using h
  refine ⟨hsum, ?_, ?_, ?_⟩
  · intro j
    have hprefix := position_prefix_lt (chosen := chosen) hc hhead j
    have hunion := position_prefix_or_suffix_lt hc hhead hchosen j
    constructor
    · rintro ⟨hlo, hhi⟩
      exact (hunion.mp hhi).resolve_left (mt hprefix.mpr (not_lt_of_ge hlo))
    · intro hj
      exact ⟨Nat.le_of_not_gt (mt hprefix.mp (not_lt_of_ge (hchosen j hj))), hunion.mpr (Or.inr hj)⟩
  · apply reverseInterval_commute_of_fixed
    intro j hj _
    obtain ⟨p, rfl⟩ := (segmentSuffixInsertionPosition false cut chosen head).surjective j
    have hp : cut ≤ p.val :=
      Nat.le_of_not_gt (mt (position_prefix_lt (chosen := chosen) hc hhead p).mpr (not_lt_of_ge hj))
    have he := outside_prefix_old_eq_before (chosen := chosen) hhead hp
    change segmentSuffixInsertionPosition false cut chosen head
      ((segmentSuffixPosition cut chosen)⁻¹ (segmentSuffixInsertionPosition false cut chosen head p)) = _
    rw [← he, Equiv.Perm.inv_def, Equiv.symm_apply_apply, he]
  ext p
  change (segmentSuffixInsertionPosition true cut chosen head p).val =
    (reverseInterval (cut - 1) (chosen.card + 1) (by omega)
      (reverseInterval cut chosen.card hsum (segmentSuffixInsertionPosition false cut chosen head p))).val
  rw [reverseInterval_apply_val, reverseInterval_apply_val]
  by_cases hp : p = head
  · subst p
    rw [head_before_val hc hhead, head_after_val hc hhead hchosen]
    split_ifs <;> omega
  · by_cases hpc : p ∈ chosen
    · have hlo := (not_lt_of_ge (hchosen p hpc))
      have hhi := (position_prefix_or_suffix_lt hc hhead hchosen p).mpr (Or.inr hpc)
      have hlow := Nat.le_of_not_gt (mt (position_prefix_lt (chosen := chosen) hc hhead p).mp hlo)
      have hstep := chosen_after_val hhead hchosen hpc
      split_ifs <;> omega
    · rw [outside_after_val hp hpc]
      by_cases hp0 : p.val < cut
      · have hb : (segmentSuffixInsertionPosition false cut chosen head p).val < cut - 1 := by
          have hlt := (position_prefix_lt (chosen := chosen) hc hhead p).mpr hp0
          have hne : (segmentSuffixInsertionPosition false cut chosen head p).val ≠
              (segmentSuffixInsertionPosition false cut chosen head head).val :=
            fun e => hp ((segmentSuffixInsertionPosition false cut chosen head).injective (Fin.ext e))
          rw [head_before_val hc hhead] at hne
          omega
        split_ifs <;> omega
      · have hb := Nat.le_of_not_gt
          (mt (position_prefix_or_suffix_lt hc hhead hchosen p).mp (not_or.mpr ⟨hp0, hpc⟩))
        split_ifs <;> omega

end Langlands.NormalizedIntertwining.Archimedean
