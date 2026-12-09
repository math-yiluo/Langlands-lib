import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixChain

/-! # Decomposition of a suffix insertion into three exchanges -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear
open private segmentSuffixKey segmentSuffixPosition_lt_iff from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffix
open private segmentSuffixEntry_re from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSuffixChain

variable {r : ℕ}

private def suffixInsertionKey (afterSuffix : Bool) (cut : ℕ) (chosen : Finset (Fin r))
    (head p : Fin r) : ℕ :=
  if p = head then (if afterSuffix then 3 * r else r)
  else if p.val < cut then p.val
  else if p ∈ chosen then 2 * r - p.val
  else 4 * r + p.val

private theorem suffixInsertionKey_injective (afterSuffix : Bool) (cut : ℕ)
    (chosen : Finset (Fin r)) (head : Fin r) :
    Function.Injective (suffixInsertionKey afterSuffix cut chosen head) := by
  intro p q hpq
  have hp := p.isLt
  have hq := q.isLt
  have hp' : 2 * r - p.val + p.val = 2 * r := Nat.sub_add_cancel (by omega)
  have hq' : 2 * r - q.val + q.val = 2 * r := Nat.sub_add_cancel (by omega)
  cases afterSuffix <;> unfold suffixInsertionKey at hpq <;> split_ifs at hpq <;>
    first | contradiction | exact Fin.ext (by omega)

/-- In the order of the old suffix stage, move the new entry to the end of
the retained prefix. If `afterSuffix` is true, also move it across the old suffix. -/
def segmentSuffixInsertionPosition (afterSuffix : Bool) (cut : ℕ)
    (chosen : Finset (Fin r)) (head : Fin r) : Equiv.Perm (Fin r) :=
  (Tuple.sort (suffixInsertionKey afterSuffix cut chosen head))⁻¹

private theorem suffixInsertionPosition_lt_iff (afterSuffix : Bool) (cut : ℕ)
    (chosen : Finset (Fin r)) (head p q : Fin r) :
    segmentSuffixInsertionPosition afterSuffix cut chosen head p <
      segmentSuffixInsertionPosition afterSuffix cut chosen head q ↔
      suffixInsertionKey afterSuffix cut chosen head p < suffixInsertionKey afterSuffix cut chosen head q := by
  have hsort : StrictMono
      (suffixInsertionKey afterSuffix cut chosen head ∘ Tuple.sort (suffixInsertionKey afterSuffix cut chosen head)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((suffixInsertionKey_injective _ _ _ _).comp (Tuple.sort _).injective)
  simpa [Function.comp_def, segmentSuffixInsertionPosition] using
    (hsort.lt_iff_lt (a := segmentSuffixInsertionPosition afterSuffix cut chosen head p)
      (b := segmentSuffixInsertionPosition afterSuffix cut chosen head q)).symm

private theorem suffix_move_prefix_iff (cut : ℕ) (chosen : Finset (Fin r)) (head p q : Fin r)
    (hhead : head.val < cut) :
    segmentSuffixPosition cut chosen p < segmentSuffixPosition cut chosen q ∧
      segmentSuffixInsertionPosition false cut chosen head q <
        segmentSuffixInsertionPosition false cut chosen head p ↔
    p = head ∧ head < q ∧ q.val < cut := by
  rw [segmentSuffixPosition_lt_iff, suffixInsertionPosition_lt_iff]
  have hp := p.isLt
  have hq := q.isLt
  have hh := head.isLt
  have hp' : 2 * r - p.val + p.val = 2 * r := Nat.sub_add_cancel (by omega)
  have hq' : 2 * r - q.val + q.val = 2 * r := Nat.sub_add_cancel (by omega)
  by_cases he : p = head
  · subst p
    by_cases hq' : q = head
    · subst q
      simp
    simp [suffixInsertionKey, segmentSuffixKey, hhead, hq']
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · by_cases hq' : q = head
    · subst q
      simp [he, suffixInsertionKey, segmentSuffixKey, hhead]
      split_ifs <;> omega
    · simp [he, hq', suffixInsertionKey, segmentSuffixKey]
      split_ifs <;> omega

private theorem suffix_move_into_iff (cut : ℕ) (chosen : Finset (Fin r)) (head p q : Fin r) :
    segmentSuffixInsertionPosition false cut chosen head p <
        segmentSuffixInsertionPosition false cut chosen head q ∧
      segmentSuffixInsertionPosition true cut chosen head q <
        segmentSuffixInsertionPosition true cut chosen head p ↔
    p = head ∧ q ≠ head ∧ cut ≤ q.val ∧ q ∈ chosen := by
  rw [suffixInsertionPosition_lt_iff, suffixInsertionPosition_lt_iff]
  have hp := p.isLt
  have hq := q.isLt
  have hh := head.isLt
  have hp' : 2 * r - p.val + p.val = 2 * r := Nat.sub_add_cancel (by omega)
  have hq' : 2 * r - q.val + q.val = 2 * r := Nat.sub_add_cancel (by omega)
  by_cases he : p = head
  · subst p
    by_cases hq' : q = head
    · subst q
      simp
    by_cases hqcut : q.val < cut
    · simp [suffixInsertionKey, hq', hqcut, not_le_of_gt hqcut, not_lt_of_ge hq.le]
    · by_cases hqc : q ∈ chosen
      · simp [suffixInsertionKey, hq', hqcut, hqc, Nat.le_of_not_gt hqcut]
        omega
      · simp [suffixInsertionKey, hq', hqcut, hqc]
        omega
  · by_cases hq' : q = head
    · subst q
      simp [he, suffixInsertionKey]
      split_ifs <;> omega
    · simp [he, hq', suffixInsertionKey]
      exact fun ha => Nat.le_of_lt ha

private theorem suffix_move_out_iff {c d : ℕ} (chosen : Finset (Fin r)) (head p q : Fin r)
    (hc : c ≤ head.val) (hd : head.val < d) (hchosen : ∀ l ∈ chosen, d ≤ (l : Fin r).val) :
    segmentSuffixInsertionPosition true d chosen head p <
        segmentSuffixInsertionPosition true d chosen head q ∧
      segmentSuffixPosition c (insert head chosen) q < segmentSuffixPosition c (insert head chosen) p ↔
    p ≠ head ∧ c ≤ p.val ∧ p.val < d ∧ q ∈ insert head chosen := by
  rw [suffixInsertionPosition_lt_iff, segmentSuffixPosition_lt_iff]
  have hp := p.isLt
  have hq := q.isLt
  have hh := head.isLt
  have hp' : 2 * r - p.val + p.val = 2 * r := Nat.sub_add_cancel (by omega)
  have hq' : 2 * r - q.val + q.val = 2 * r := Nat.sub_add_cancel (by omega)
  have hh' : 2 * r - head.val + head.val = 2 * r := Nat.sub_add_cancel (by omega)
  have hd' : c ≤ d := by omega
  have hhead : head ∉ chosen := fun he => (not_le_of_gt hd) (hchosen head he)
  by_cases hph : p = head <;> by_cases hqh : q = head <;>
    by_cases hpc : p ∈ chosen <;> by_cases hqc : q ∈ chosen <;>
    try (subst p; contradiction)
  all_goals try have := hchosen p hpc
  all_goals try have := hchosen q hqc
  all_goals try subst p
  all_goals try subst q
  all_goals try simp_all [suffixInsertionKey, segmentSuffixKey, not_lt.mpr hc]
  all_goals split_ifs
  all_goals try have hpCut : d ≤ p.val := hchosen p hpc
  all_goals try have hqCut : d ≤ q.val := hchosen q hqc
  all_goals omega

private theorem mem_transition_inversions_iff (old new : Equiv.Perm (Fin r)) (p q : Fin r) :
    (old p, old q) ∈ permutationInversions r (new * old⁻¹) ↔
      old p < old q ∧ new q < new p := by
  rw [mem_permutationInversions_iff]
  simp

/-- Inversions of the exchange moving the head to the end of the old prefix
have equal real exponents. -/
theorem segmentSuffixInsertion_prefix_equal {level : Fin r → ℝ} (hlevel : Antitone level)
    (head : Fin r) (chosen : Finset (Fin r)) (p q : Fin r) :
    let d := segmentSuffixCut level (level head)
    let old := segmentSuffixPosition d chosen
    let next := segmentSuffixInsertionPosition false d chosen head
    (old p, old q) ∈ permutationInversions r (next * old⁻¹) → level p = level q := by
  dsimp only
  rw [mem_transition_inversions_iff, suffix_move_prefix_iff _ _ _ _ _
    ((lt_segmentSuffixCut_iff hlevel).mpr le_rfl)]
  rintro ⟨rfl, hpq, hq⟩
  exact le_antisymm ((lt_segmentSuffixCut_iff hlevel).mp hq) (hlevel hpq.le)

/-- The exchange inserting the head across the extracted suffix inverts
exactly the head and each suffix entry. -/
theorem segmentSuffixInsertion_inside_inversions (cut : ℕ) (chosen : Finset (Fin r))
    (head p q : Fin r) :
    let old := segmentSuffixInsertionPosition false cut chosen head
    let next := segmentSuffixInsertionPosition true cut chosen head
    (old p, old q) ∈ permutationInversions r (next * old⁻¹) ↔
      p = head ∧ q ≠ head ∧ cut ≤ q.val ∧ q ∈ chosen := by
  dsimp only
  rw [mem_transition_inversions_iff, suffix_move_into_iff]

/-- After insertion, the permutation to the next suffix stage crosses the
enlarged suffix only with outside entries in the band of width one above its head. -/
theorem segmentSuffixInsertion_outside_inversions {level : Fin r → ℝ} (hlevel : Antitone level)
    (head : Fin r) (chosen : Finset (Fin r))
    (hchosen : ∀ l ∈ chosen, level l < level head) (p q : Fin r) :
    let d := segmentSuffixCut level (level head)
    let c := segmentSuffixCut level (level head + 1)
    let old := segmentSuffixInsertionPosition true d chosen head
    let next := segmentSuffixPosition c (insert head chosen)
    (old p, old q) ∈ permutationInversions r (next * old⁻¹) ↔
      p ≠ head ∧ level head ≤ level p ∧ level p < level head + 1 ∧ q ∈ insert head chosen := by
  dsimp only
  have hc : segmentSuffixCut level (level head + 1) ≤ head.val := by
    apply le_of_not_gt
    intro h
    have := (lt_segmentSuffixCut_iff hlevel).mp h
    linarith
  have hd : head.val < segmentSuffixCut level (level head) :=
    (lt_segmentSuffixCut_iff hlevel).mpr le_rfl
  have hz (l : Fin r) (hl : l ∈ chosen) : segmentSuffixCut level (level head) ≤ l.val := by
    exact le_of_not_gt fun h => (not_le_of_gt (hchosen l hl)) ((lt_segmentSuffixCut_iff hlevel).mp h)
  rw [mem_transition_inversions_iff, suffix_move_out_iff _ _ _ _ hc hd hz, lt_segmentSuffixCut_iff hlevel,
    ← not_lt, lt_segmentSuffixCut_iff hlevel, not_le]
  tauto

/-- In both intermediate orders, the old suffix and head occupy a
contiguous set of positions. -/
theorem segmentSuffixInsertion_contiguous (afterSuffix : Bool) (cut : ℕ) (chosen : Finset (Fin r))
    (head : Fin r) (hchosen : ∀ l ∈ chosen, cut ≤ (l : Fin r).val) :
    let pos := segmentSuffixInsertionPosition afterSuffix cut chosen head
    ∀ p ∈ insert head chosen, ∀ q ∈ insert head chosen, ∀ u,
      pos p ≤ pos u → pos u ≤ pos q → u ∈ insert head chosen := by
  intro pos p hp q hq u hpu huq
  have hbounds (l : Fin r) (hl : l ∈ insert head chosen) :
      r ≤ suffixInsertionKey afterSuffix cut chosen head l ∧
        suffixInsertionKey afterSuffix cut chosen head l ≤ 3 * r := by
    by_cases he : l = head
    · subst l
      have h : r ≤ 3 * r := by omega
      cases afterSuffix <;> simp [suffixInsertionKey, h]
    · have hmem := (Finset.mem_insert.mp hl).resolve_left he
      have hb := l.isLt
      simp only [suffixInsertionKey, he, ite_false, not_lt.mpr (hchosen l hmem), hmem, ite_true]
      omega
  by_contra hn
  have hne : u ≠ head := fun he => hn (Finset.mem_insert.mpr (Or.inl he))
  have hnc : u ∉ chosen := fun hu => hn (Finset.mem_insert.mpr (Or.inr hu))
  have h₀ : suffixInsertionKey afterSuffix cut chosen head p ≤
      suffixInsertionKey afterSuffix cut chosen head u := by
    apply le_of_not_gt
    intro h
    exact not_lt_of_ge hpu ((suffixInsertionPosition_lt_iff _ _ _ _ _ _).mpr h)
  have h₁ : suffixInsertionKey afterSuffix cut chosen head u ≤
      suffixInsertionKey afterSuffix cut chosen head q := by
    apply le_of_not_gt
    intro h
    exact not_lt_of_ge huq ((suffixInsertionPosition_lt_iff _ _ _ _ _ _).mpr h)
  have hbetween : r ≤ suffixInsertionKey afterSuffix cut chosen head u ∧
      suffixInsertionKey afterSuffix cut chosen head u ≤ 3 * r :=
    ⟨(hbounds p hp).1.trans h₀, h₁.trans (hbounds q hq).2⟩
  have hu := u.isLt
  simp only [suffixInsertionKey, hne, hnc, ite_false] at hbetween
  split_ifs at hbetween <;> omega

variable {m : ℕ}

/-- The entries of the already extracted suffix are below the next head. -/
theorem segmentSuffixEntries_level_lt (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) (d : Fin (k i + 1)) :
    ∀ p ∈ segmentSuffixEntries k u i (d.val + 1),
      (segmentParameter k μ (u p)).re < (segmentParameter k μ (u (segmentSuffixEntry k u i d))).re := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  rw [segmentSuffixEntry_re, segmentSuffixEntry_re]
  have hj' : d.val + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
  have h : (d.val : ℝ) < j.val := by exact_mod_cast (show d.val < j.val by omega)
  linarith

/-- The three exchanges in a suffix insertion have respectively equal
exponents, one internal head crossing, and the outside unit band. -/
def DiscreteSeriesSuffixInsertionStatement : Prop :=
  ∀ (r : ℕ) (level : Fin r → ℝ) (head : Fin r) (chosen : Finset (Fin r)),
    Antitone level → (∀ l ∈ chosen, level l < level head) →
    let d := segmentSuffixCut level (level head)
    let c := segmentSuffixCut level (level head + 1)
    let old := segmentSuffixPosition d chosen
    let before := segmentSuffixInsertionPosition false d chosen head
    let after := segmentSuffixInsertionPosition true d chosen head
    let next := segmentSuffixPosition c (insert head chosen)
    (∀ p q, (old p, old q) ∈ permutationInversions r (before * old⁻¹) → level p = level q) ∧
    (∀ p q, (before p, before q) ∈ permutationInversions r (after * before⁻¹) ↔
      p = head ∧ q ∈ chosen) ∧
    (∀ p q, (after p, after q) ∈ permutationInversions r (next * after⁻¹) ↔
      p ≠ head ∧ level head ≤ level p ∧ level p < level head + 1 ∧ q ∈ insert head chosen)

theorem discreteSeriesSuffixInsertion : DiscreteSeriesSuffixInsertionStatement := by
  intro r level head chosen hlevel hchosen d c old before after next
  refine ⟨segmentSuffixInsertion_prefix_equal hlevel head chosen, ?_,
    segmentSuffixInsertion_outside_inversions hlevel head chosen hchosen⟩
  intro p q
  have he := segmentSuffixInsertion_inside_inversions d chosen head p q
  change (before p, before q) ∈ permutationInversions r (after * before⁻¹) ↔ _ at he
  rw [he]
  exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, fun he => by
      subst q
      exact (lt_irrefl _) (hchosen head h.2), le_of_not_gt fun hq =>
        (not_le_of_gt (hchosen q h.2)) ((lt_segmentSuffixCut_iff hlevel).mp hq), h.2⟩⟩

end Langlands.NormalizedIntertwining.Archimedean
