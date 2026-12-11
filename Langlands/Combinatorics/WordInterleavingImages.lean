import Langlands.Combinatorics.IncreasingWordsInterleaving

/-! # Images and reversals of word interleavings -/

namespace Langlands.Combinatorics

universe u v

variable {α : Type u} {β : Type v}

private theorem map_tail (g : α → β) (v : List α) (rest : List (List α)) :
    (if v.isEmpty then rest else v :: rest).map (List.map g) =
      if (v.map g).isEmpty then rest.map (List.map g) else v.map g :: rest.map (List.map g) := by
  cases v <;> rfl

private theorem map_tail_reverse (v : List α) (rest : List (List α)) :
    (if v.isEmpty then rest else v :: rest).map List.reverse =
      if v.reverse.isEmpty then rest.map List.reverse
      else v.reverse :: rest.map List.reverse := by
  cases v with
  | nil => rfl
  | cons b v => simp

private theorem tail_perm (u : List α) {l l' : List (List α)} (h : l.Perm l') :
    (if u.isEmpty then l else u :: l).Perm (if u.isEmpty then l' else u :: l') := by
  cases u with
  | nil => exact h
  | cons b u => exact h.cons (b :: u)

private theorem tail_cons (u x : List α) (l : List (List α)) :
    (if u.isEmpty then x :: l else u :: x :: l).Perm (x :: if u.isEmpty then l else u :: l) := by
  cases u with
  | nil => exact List.Perm.refl _
  | cons b u => exact List.Perm.swap _ _ _

private theorem tail_comm (u v : List α) (l : List (List α)) :
    (if u.isEmpty then (if v.isEmpty then l else v :: l)
      else u :: if v.isEmpty then l else v :: l).Perm
    (if v.isEmpty then (if u.isEmpty then l else u :: l)
      else v :: if u.isEmpty then l else u :: l) := by
  cases u with
  | nil => exact List.Perm.refl _
  | cons b u =>
    cases v with
    | nil => exact List.Perm.refl _
    | cons c v => exact List.Perm.swap _ _ _

private theorem eq_nil_of_isWordInterleaving_nil {words : List (List α)}
    (h : IsWordInterleaving words []) : words = [] := by
  cases h
  rfl

/-- Applying a map to every letter preserves interleavings. -/
theorem IsWordInterleaving.map (g : α → β) {words : List (List α)} {w : List α}
    (h : IsWordInterleaving words w) :
    IsWordInterleaving (words.map (List.map g)) (w.map g) := by
  induction h with
  | nil => exact .nil
  | @cons a v w rest words hp hw ih =>
    rw [map_tail] at ih
    exact .cons (hp.map (List.map g)) ih

/-- An interleaving of the images of words under an injective map comes from an
interleaving of the words. -/
theorem IsWordInterleaving.of_map {g : α → β} (hg : Function.Injective g)
    {words : List (List α)} {w : List α}
    (h : IsWordInterleaving (words.map (List.map g)) (w.map g)) :
    IsWordInterleaving words w := by
  cases w with
  | nil =>
    have hn := eq_nil_of_isWordInterleaving_nil h
    rw [List.map_eq_nil_iff] at hn
    subst hn
    exact .nil
  | cons a w =>
    have : Nonempty α := ⟨a⟩
    have hγ : Function.LeftInverse (Function.invFun g) g := Function.leftInverse_invFun hg
    have e (x : List α) : (x.map g).map (Function.invFun g) = x := by
      rw [List.map_map, hγ.comp_eq_id, List.map_id]
    have e1 : (words.map (List.map g)).map (List.map (Function.invFun g)) = words := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) (fun x _ => e x)).trans (List.map_id _)
    have h' := h.map (Function.invFun g)
    rw [e1, e (a :: w)] at h'
    exact h'

/-- Adding a last letter to a source word adds it at the end of an interleaving. -/
theorem IsWordInterleaving.snoc {words' : List (List α)} {w : List α}
    (h : IsWordInterleaving words' w) :
    ∀ {words : List (List α)} {v : List α} {a : α} {rest : List (List α)},
      words'.Perm (if v.isEmpty then rest else v :: rest) →
      words.Perm ((v ++ [a]) :: rest) → IsWordInterleaving words (w ++ [a]) := by
  classical
  induction h with
  | nil =>
    intro words v a rest h₁ h₂
    have h₀ := h₁.symm.eq_nil
    cases v with
    | nil =>
      have hr : rest = [] := h₀
      subst hr
      exact .cons h₂ .nil
    | cons b v => simp at h₀
  | @cons b u w' rest' words' hp hw ih =>
    intro words v a rest h₁ h₂
    have h₃ : ((b :: u) :: rest').Perm (if v.isEmpty then rest else v :: rest) := hp.symm.trans h₁
    by_cases hv : v = b :: u
    · subst hv
      have hrest : rest'.Perm rest := List.Perm.cons_inv h₃
      have hw' : IsWordInterleaving ((u ++ [a]) :: rest) (w' ++ [a]) :=
        ih (tail_perm u hrest) (List.Perm.refl _)
      have hne : (u ++ [a]).isEmpty = false := by simp
      refine .cons (a := b) (v := u ++ [a]) (rest := rest) h₂ ?_
      rw [hne]
      exact hw'
    · have hmem' : (b :: u) ∈ (if v.isEmpty then rest else v :: rest) :=
        h₃.subset (List.mem_cons_self ..)
      have hmem : (b :: u) ∈ rest := by
        cases v with
        | nil => exact hmem'
        | cons c v =>
          rcases List.mem_cons.mp hmem' with h | h
          · exact absurd h.symm hv
          · exact h
      have herase : (if v.isEmpty then rest else v :: rest).erase (b :: u) =
          if v.isEmpty then rest.erase (b :: u) else v :: rest.erase (b :: u) := by
        cases v with
        | nil => rfl
        | cons c v =>
          exact List.erase_cons_tail (by simpa using hv)
      have hrest : rest'.Perm (if v.isEmpty then rest.erase (b :: u)
          else v :: rest.erase (b :: u)) := by
        rw [← herase]
        exact (List.cons_perm_iff_perm_erase.mp h₃).2
      have hp' : words.Perm ((b :: u) :: (v ++ [a]) :: rest.erase (b :: u)) :=
        h₂.trans (((List.perm_cons_erase hmem).cons _).trans (List.Perm.swap _ _ _))
      have hw' := ih (words := if u.isEmpty then (v ++ [a]) :: rest.erase (b :: u)
          else u :: (v ++ [a]) :: rest.erase (b :: u))
        (v := v) (a := a) (rest := if u.isEmpty then rest.erase (b :: u)
          else u :: rest.erase (b :: u))
        ((tail_perm u hrest).trans (tail_comm u v _)) (tail_cons u (v ++ [a]) _)
      exact .cons hp' hw'

/-- Reversing every source word reverses an interleaving. -/
theorem IsWordInterleaving.reverse {words : List (List α)} {w : List α}
    (h : IsWordInterleaving words w) :
    IsWordInterleaving (words.map List.reverse) w.reverse := by
  induction h with
  | nil => exact .nil
  | @cons a v w rest words hp hw ih =>
    rw [List.reverse_cons]
    have hp' := hp.map List.reverse
    simp only [List.map_cons, List.reverse_cons] at hp'
    exact ih.snoc (v := v.reverse) (rest := rest.map List.reverse)
      (List.Perm.of_eq (map_tail_reverse v rest)) hp'

/-- An interleaving of reversed words reverses to an interleaving of the words. -/
theorem IsWordInterleaving.of_reverse {words : List (List α)} {w : List α}
    (h : IsWordInterleaving (words.map List.reverse) w.reverse) :
    IsWordInterleaving words w := by
  simpa only [List.map_map, List.reverse_reverse, Function.comp_def, List.map_id'] using
    h.reverse

end Langlands.Combinatorics
