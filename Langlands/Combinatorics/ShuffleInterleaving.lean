import Langlands.Combinatorics.IncreasingWordsInterleaving
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-! # Shuffles of concatenated words are interleavings -/

namespace Langlands.Combinatorics

universe u

variable {α : Type u}

private theorem filterMap_ite_eq_map_filter {β γ : Type*} (l : List β) (P : β → Bool)
    (f : β → γ) :
    l.filterMap (fun x => if P x then some (f x) else none) = (l.filter P).map f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : P x
    · simp [hx, ih]
    · simp [hx, ih]

/-- The word obtained by moving letters. The letters are indexed by pairs `⟨i, j⟩` with
`j < L i` (letter `j` of word `i`); `φ` numbers these pairs by `Fin N`, and the permutation
`w` of `Fin N` moves the letter at position `φ ⟨i, j⟩` to position `w (φ ⟨i, j⟩)`. -/
def shuffleWord {k N : ℕ} {L : Fin k → ℕ} (φ : (Σ i, Fin (L i)) ≃ Fin N)
    (w : Equiv.Perm (Fin N)) (letter : (Σ i, Fin (L i)) → α) : List α :=
  List.ofFn fun p => letter (φ.symm (w.symm p))

/-- **Shuffles are interleavings.** If the permutation `w` keeps the letters of each
word `i` in their order, then `shuffleWord φ w letter` interleaves the words
`List.ofFn fun j => letter ⟨i, j⟩`, provided that no word is empty. -/
theorem IsWordInterleaving.of_shuffle {k N : ℕ} {L : Fin k → ℕ} (hL : ∀ i, 0 < L i)
    (φ : (Σ i, Fin (L i)) ≃ Fin N) (w : Equiv.Perm (Fin N))
    (hw : ∀ i, StrictMono fun j : Fin (L i) => w (φ ⟨i, j⟩))
    (letter : (Σ i, Fin (L i)) → α) :
    IsWordInterleaving (List.ofFn fun i => List.ofFn fun j => letter ⟨i, j⟩)
      (shuffleWord φ w letter) := by
  classical
  unfold shuffleWord
  let src : Fin N → Σ i, Fin (L i) := fun p => φ.symm (w.symm p)
  let tagged : List (Fin k × α) := List.ofFn fun p => ((src p).1, letter (src p))
  have h := IsWordInterleaving.of_tagged (List.finRange k) tagged (List.nodup_finRange k)
    (fun x _ => List.mem_finRange x.1)
  have hsnd : tagged.map Prod.snd = List.ofFn fun p => letter (src p) := by
    simp only [tagged, List.map_ofFn]
    rfl
  -- the letters with tag `t`, in order
  have hword : ∀ t : Fin k, wordAtTag t tagged = List.ofFn fun j => letter ⟨t, j⟩ := by
    intro t
    let pos : Fin (L t) → Fin N := fun j => w (φ ⟨t, j⟩)
    have hpos : StrictMono pos := hw t
    have hfilter : (List.finRange N).filter (fun p => decide ((src p).1 = t)) =
        (List.finRange (L t)).map pos := by
      refine List.Perm.eq_of_pairwise (le := (· < ·))
        (fun _ _ _ _ hab hba => absurd hba (lt_asymm hab)) ?_ ?_ ?_
      · exact (List.pairwise_lt_finRange N).filter _
      · exact (List.pairwise_map.2 ((List.pairwise_lt_finRange (L t)).imp
          (fun hij => hpos hij)))
      · apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange N).filter _)
          ((List.nodup_finRange (L t)).map hpos.injective)).2
        intro p
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_map]
        constructor
        · intro hp
          refine ⟨Fin.cast (by rw [hp]) (src p).2, ?_⟩
          have key : ∀ (x : Σ i, Fin (L i)) (hx : x.1 = t),
              x = ⟨t, Fin.cast (by rw [hx]) x.2⟩ := by
            rintro ⟨i, j⟩ hx
            subst hx
            rfl
          have hs : src p = ⟨t, Fin.cast (by rw [hp]) (src p).2⟩ := key (src p) hp
          change w (φ ⟨t, Fin.cast (by rw [hp]) (src p).2⟩) = p
          rw [← hs]
          simp [src]
        · rintro ⟨j, rfl⟩
          simp [src, pos]
    unfold wordAtTag
    simp only [tagged, List.ofFn_eq_map, List.filterMap_map]
    have := filterMap_ite_eq_map_filter (List.finRange N) (fun p => decide ((src p).1 = t))
      (fun p => letter (src p))
    simp only [decide_eq_true_eq] at this
    show List.filterMap (fun p => if (src p).1 = t then some (letter (src p)) else none)
      (List.finRange N) = _
    rw [this, hfilter, List.map_map]
    congr 1
    funext j
    simp [src, pos]
  have hwords : ((List.finRange k).map fun t => wordAtTag t tagged).filter
      (fun v => !v.isEmpty) = List.ofFn fun i => List.ofFn fun j => letter ⟨i, j⟩ := by
    rw [List.filter_eq_self.2]
    · rw [List.ofFn_eq_map]
      exact List.map_congr_left (fun t _ => hword t)
    · intro v hv
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
      rw [hword t]
      simp [List.ofFn_eq_nil_iff, (hL t).ne']
  rw [hwords, hsnd] at h
  exact h

end Langlands.Combinatorics
