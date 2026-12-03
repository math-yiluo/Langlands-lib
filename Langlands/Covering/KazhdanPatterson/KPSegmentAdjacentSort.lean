import Langlands.Representation.Classification.SegmentFullJacquetEdges

/-! # Adjacent comparisons of permutations of a segment word -/

namespace Langlands.KazhdanPatterson

open SegmentFullJacquet (adjacentSwap exists_descent_of_ne_one)
open scoped BigOperators

private def wordPositionSum {m : ℕ} (w : Equiv.Perm (Fin m)) : ℕ :=
  ∑ i : Fin m, i.val * (w i).val

private theorem wordPositionSum_lt_of_adjacent_descent {m k : ℕ} (hk : k + 1 < m)
    (w : Equiv.Perm (Fin m)) (h : w ⟨k + 1, hk⟩ < w ⟨k, by omega⟩) :
    wordPositionSum w < wordPositionSum (w * adjacentSwap k hk) := by
  let a : Fin m := ⟨k, by omega⟩
  let b : Fin m := ⟨k + 1, hk⟩
  have hab : a ≠ b := by
    intro hab
    have hv := congrArg Fin.val hab
    change k = k + 1 at hv
    omega
  let s := (Finset.univ.erase b).erase a
  have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
  have hsplit (v : Equiv.Perm (Fin m)) :
      wordPositionSum v = (∑ i ∈ s, i.val * (v i).val) +
        a.val * (v a).val + b.val * (v b).val := by
    unfold wordPositionSum
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), ← Finset.sum_erase_add _ _ ha]
  have hs : (∑ i ∈ s, i.val * ((w * adjacentSwap k hk) i).val) = ∑ i ∈ s, i.val * (w i).val := by
    apply Finset.sum_congr rfl
    intro i hi
    have hai := Finset.ne_of_mem_erase hi
    have hbi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    change i.val * (w (Equiv.swap a b i)).val = i.val * (w i).val
    rw [Equiv.swap_apply_of_ne_of_ne hai hbi]
  rw [hsplit w, hsplit (w * adjacentSwap k hk), hs]
  change (∑ i ∈ s, i.val * (w i).val) + k * (w a).val + (k + 1) * (w b).val <
    (∑ i ∈ s, i.val * (w i).val) + k * (w (Equiv.swap a b a)).val +
      (k + 1) * (w (Equiv.swap a b b)).val
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.add_mul, Nat.add_mul]
  change (w b).val < (w a).val at h
  omega

/-- A set of segment words closed under correcting adjacent descents consists only of the
ascending word if it excludes the adjacent transpositions of that word. -/
theorem eq_one_of_adjacent_descent_closed {m : ℕ} (P : Equiv.Perm (Fin m) → Prop)
    (hclosed : ∀ w, P w → ∀ k (hk : k + 1 < m),
      w ⟨k + 1, hk⟩ < w ⟨k, by omega⟩ → P (w * adjacentSwap k hk))
    (hexclude : ∀ k (hk : k + 1 < m), ¬ P (adjacentSwap k hk))
    (w : Equiv.Perm (Fin m)) (hw : P w) : w = 1 := by
  classical
  by_contra hne
  let s := Finset.univ.filter fun v : Equiv.Perm (Fin m) => P v ∧ v ≠ 1
  have hs : s.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hne⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s wordPositionSum hs
  have hv' := (Finset.mem_filter.mp hv).2
  obtain ⟨k, hk, hdesc⟩ := exists_descent_of_ne_one hv'.2
  have hP := hclosed v hv'.1 k hk hdesc
  have hid : v * adjacentSwap k hk = 1 := by
    by_contra hbad
    have hmem : v * adjacentSwap k hk ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hbad⟩
    exact (not_lt_of_ge (hmax _ hmem)) (wordPositionSum_lt_of_adjacent_descent hk v hdesc)
  have h : v = adjacentSwap k hk := by
    have hsq : adjacentSwap k hk * adjacentSwap k hk = (1 : Equiv.Perm (Fin m)) :=
      Equiv.swap_mul_self _ _
    have he := congrArg (· * adjacentSwap k hk) hid
    simpa only [mul_assoc, hsq, mul_one, one_mul] using he
  exact hexclude k hk (h ▸ hv'.1)

/-- The descending version, obtained by reversing the labels of the blocks. -/
theorem eq_revPerm_of_adjacent_ascent_closed {m : ℕ} (P : Equiv.Perm (Fin m) → Prop)
    (hclosed : ∀ w, P w → ∀ k (hk : k + 1 < m),
      w ⟨k, by omega⟩ < w ⟨k + 1, hk⟩ → P (w * adjacentSwap k hk))
    (hexclude : ∀ k (hk : k + 1 < m), ¬ P (Fin.revPerm * adjacentSwap k hk))
    (w : Equiv.Perm (Fin m)) (hw : P w) : w = Fin.revPerm := by
  let rev : Equiv.Perm (Fin m) := Fin.revPerm
  have hrr : rev * rev = 1 := by
    ext i
    simp [rev]
  let Q : Equiv.Perm (Fin m) → Prop := fun v => P (rev * v)
  have hQ : Q (rev * w) := by simpa only [Q, ← mul_assoc, hrr, one_mul] using hw
  have hclosedQ (v : Equiv.Perm (Fin m)) (hv : Q v) (k : ℕ) (hk : k + 1 < m)
      (h : v ⟨k + 1, hk⟩ < v ⟨k, by omega⟩) : Q (v * adjacentSwap k hk) := by
    have hasc : (rev * v) ⟨k, by omega⟩ < (rev * v) ⟨k + 1, hk⟩ := by
      simpa only [rev, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using h
    simpa only [Q, mul_assoc] using hclosed (rev * v) hv k hk hasc
  have h := eq_one_of_adjacent_descent_closed Q hclosedQ hexclude (rev * w) hQ
  have he := congrArg (rev * ·) h
  simpa only [← mul_assoc, hrr, one_mul, mul_one] using he

/-- A word and the word with a pair of adjacent slots interchanged have the
same labels at the singleton slots of the adjacent merge. These are the only
two words with those singleton labels. -/
theorem eq_or_eq_adjacentSwap_of_eq_on_singletons {m k : ℕ} (hk : k + 1 < m)
    {w v : Equiv.Perm (Fin m)}
    (h : ∀ i : Fin m, i.val ≠ k → i.val ≠ k + 1 → v i = w i) :
    v = w ∨ v = w * adjacentSwap k hk := by
  let a : Fin m := ⟨k, by omega⟩
  let b : Fin m := ⟨k + 1, hk⟩
  have hab : a ≠ b := fun he => by
    have hv : k = k + 1 := congrArg Fin.val he
    omega
  have hout (i : Fin m) (ha : i ≠ a) (hb : i ≠ b) : v i = w i :=
    h i (fun hi => ha (Fin.ext hi)) (fun hi => hb (Fin.ext hi))
  have hpair (i : Fin m) (hi : i = a ∨ i = b) : v i = w a ∨ v i = w b := by
    obtain ⟨j, hj⟩ := w.surjective (v i)
    by_cases hja : j = a
    · exact Or.inl (by simpa only [hja] using hj.symm)
    by_cases hjb : j = b
    · exact Or.inr (by simpa only [hjb] using hj.symm)
    have he := v.injective ((hout j hja hjb).trans hj)
    exact (hi.elim (fun h => hja (he.trans h)) (fun h => hjb (he.trans h))).elim
  rcases hpair a (.inl rfl) with ha | ha
  · have hb : v b = w b := (hpair b (.inr rfl)).resolve_left fun he =>
      hab (v.injective (ha.trans he.symm))
    left
    apply Equiv.ext
    intro i
    by_cases hi : i = a
    · subst i
      exact ha
    by_cases hj : i = b
    · subst i
      exact hb
    exact hout i hi hj
  · have hb : v b = w a := (hpair b (.inr rfl)).resolve_right fun he =>
      hab (v.injective (ha.trans he.symm))
    right
    apply Equiv.ext
    intro i
    change v i = w (Equiv.swap a b i)
    by_cases hi : i = a
    · subst i
      simpa only [Equiv.swap_apply_left] using ha
    by_cases hj : i = b
    · subst i
      simpa only [Equiv.swap_apply_right] using hb
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    exact hout i hi hj

/-- The weighted sum of the singleton labels of an adjacent merge, with the
merged pair omitted. -/
def adjacentSingletonWeight {m : ℕ} (k : ℕ) (w : Equiv.Perm (Fin m)) : ℕ :=
  ∑ i : Fin m, (if i.val = k ∨ i.val = k + 1 then 0 else (w i).val) * (m + 1) ^ i.val

/-- Equality of these weighted sums forces agreement on all singleton
slots of the adjacent merge. -/
theorem eq_or_eq_adjacentSwap_of_singletonWeight_eq {m k : ℕ} (hk : k + 1 < m)
    {w v : Equiv.Perm (Fin m)} (h : adjacentSingletonWeight k v = adjacentSingletonWeight k w) :
    v = w ∨ v = w * adjacentSwap k hk := by
  let d (u : Equiv.Perm (Fin m)) (i : Fin m) :=
    if i.val = k ∨ i.val = k + 1 then 0 else (u i).val
  have hd (u : Equiv.Perm (Fin m)) (i : Fin m) : d u i < m + 1 := by
    unfold d
    split_ifs
    · omega
    · exact (u i).isLt.trans (Nat.lt_succ_self _)
  have he : d v = d w := SegmentFullJacquet.digits_sum_injective (hd v) (hd w) h
  refine eq_or_eq_adjacentSwap_of_eq_on_singletons hk fun i h₁ h₂ => Fin.ext ?_
  simpa only [d, ite_eq_right (not_or.mpr ⟨h₁, h₂⟩)] using congrFun he i

end Langlands.KazhdanPatterson
