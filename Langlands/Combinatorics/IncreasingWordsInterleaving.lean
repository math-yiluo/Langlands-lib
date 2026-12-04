import Mathlib.Data.List.Lex
import Mathlib.Data.List.Sort
import Mathlib.Data.List.SplitBy

/-! # The extremal interleaving of increasing words -/

namespace Langlands.Combinatorics

universe u

variable {α : Type u}

/-- Interleave a list of nonempty words, taking the letters of each word in order. -/
inductive IsWordInterleaving : List (List α) → List α → Prop
  | nil : IsWordInterleaving [] []
  | cons {a : α} {v w : List α} {rest words : List (List α)}
      (hp : words.Perm ((a :: v) :: rest))
      (hw : IsWordInterleaving (if v.isEmpty then rest else v :: rest) w) :
      IsWordInterleaving words (a :: w)

private theorem IsWordInterleaving.prepend {words : List (List α)} {w : List α}
    (h : IsWordInterleaving words w) :
    ∀ v : List α, IsWordInterleaving (if v.isEmpty then words else v :: words) (v ++ w)
  | [] => h
  | _ :: v => .cons (List.Perm.refl _) (h.prepend v)

/-- Reading consecutive words in their supplied order is an interleaving. -/
theorem IsWordInterleaving.of_flatten (l : List (List α)) (hn : [] ∉ l) :
    IsWordInterleaving l l.flatten := by
  induction l with
  | nil => exact .nil
  | cons v l ih =>
    cases v with
    | nil => simp at hn
    | cons a v =>
      exact (ih (fun h => hn (List.mem_cons_of_mem _ h))).prepend (a :: v)

/-- Reordering the source words preserves the interleaving relation. -/
theorem IsWordInterleaving.of_perm {l l' : List (List α)} {w : List α}
    (h : IsWordInterleaving l w) (hp : l'.Perm l) : IsWordInterleaving l' w := by
  cases h with
  | nil =>
    have he : l' = [] := List.eq_nil_of_length_eq_zero hp.length_eq
    subst l'
    exact .nil
  | cons hperm hw => exact .cons (hp.trans hperm) hw

section Tags

variable {β : Type*} [DecidableEq β]

/-- Read the letters with a specified source tag. -/
def wordAtTag (tag : β) (letters : List (β × α)) : List α :=
  letters.filterMap fun letter => if letter.1 = tag then some letter.2 else none

private def wordsAtTags (tags : List β) (letters : List (β × α)) : List (List α) :=
  (tags.map fun tag => wordAtTag tag letters).filter fun w => !w.isEmpty

/-- Reading a tagged list in order interleaves its tag subsequences. The tag
list supplies each source at most once and can include unused tags. -/
theorem IsWordInterleaving.of_tagged (tags : List β) (letters : List (β × α))
    (hn : tags.Nodup) (hTags : ∀ letter ∈ letters, letter.1 ∈ tags) :
    IsWordInterleaving
      ((tags.map fun tag => wordAtTag tag letters).filter fun w => !w.isEmpty)
      (letters.map Prod.snd) := by
  change IsWordInterleaving (wordsAtTags tags letters) (letters.map Prod.snd)
  induction letters with
  | nil =>
    have h : wordsAtTags tags ([] : List (β × α)) = [] := by
      clear hn hTags
      induction tags with
      | nil => rfl
      | cons t tags _ => simp [wordsAtTags, wordAtTag]
    rw [h]
    exact .nil
  | cons letter letters ih =>
    obtain ⟨b, a⟩ := letter
    have hmem : b ∈ tags := hTags (b, a) (by simp)
    let others := tags.erase b
    have hp : tags.Perm (b :: others) := List.perm_cons_erase hmem
    have hnot : b ∉ others := (List.nodup_cons.mp (hp.nodup_iff.mp hn)).1
    let v := wordAtTag b letters
    let rest := wordsAtTags others letters
    have hread : (others.map fun tag => wordAtTag tag ((b, a) :: letters)) =
        others.map (fun tag => wordAtTag tag letters) := by
      apply List.map_congr_left
      intro tag htag
      have hne : b ≠ tag := fun h => hnot (h.symm ▸ htag)
      simp [wordAtTag, hne]
    have hhead : wordAtTag b ((b, a) :: letters) = a :: v := by simp [v, wordAtTag]
    have hwords : wordsAtTags (b :: others) ((b, a) :: letters) = (a :: v) :: rest := by
      unfold wordsAtTags
      rw [List.map_cons, hhead, hread]
      rfl
    have htail : wordsAtTags (b :: others) letters = if v.isEmpty then rest else v :: rest := by
      change (v :: others.map fun tag => wordAtTag tag letters).filter (fun w => !w.isEmpty) = _
      rw [List.filter_cons]
      cases v.isEmpty <;> rfl
    have hp₁ : (wordsAtTags tags ((b, a) :: letters)).Perm ((a :: v) :: rest) := by
      rw [← hwords]
      exact (hp.map _).filter _
    have hp₂ : (wordsAtTags (b :: others) letters).Perm (wordsAtTags tags letters) :=
      (hp.symm.map _).filter _
    have hinter := (ih (fun t ht => hTags t (List.mem_cons_of_mem _ ht))).of_perm hp₂
    rw [htail] at hinter
    exact .cons hp₁ hinter

end Tags

variable [LinearOrder α]

private theorem head_le_of_cons_le {a b : α} {v w : List α} (h : a :: v ≤ b :: w) :
    a ≤ b := by
  rcases lt_or_eq_of_le h with h | h
  · exact List.head_le_of_lt h
  · exact (List.cons.inj h).1.le

private theorem head_le_of_le_cons {a b : α} {v w : List α} (ha : b ∈ v.head?)
    (h : v ≤ a :: w) : b ≤ a := by
  rw [← List.cons_head?_tail ha] at h
  exact head_le_of_cons_le h

private theorem lex_append_lt_of_head_bound {a : α} {p q l r : List α}
    (hpq : List.Lex (· < ·) p q) (hq : ∀ b ∈ q, a < b) (hl : ∀ b ∈ l.head?, b ≤ a) :
    List.Lex (· < ·) (p ++ l) (q ++ r) := by
  induction hpq with
  | nil =>
      cases l with
      | nil => exact List.Lex.nil
      | cons x xs =>
        exact List.Lex.rel ((hl x (by simp)).trans_lt (hq _ (by simp)))
  | rel h => exact List.Lex.rel h
  | cons h ih => exact List.Lex.cons (ih (fun b hb => hq b (List.mem_cons_of_mem _ hb)))

private theorem head_le_flatten_of_head_bound (a : α) (rest : List (List α))
    (h : ∀ w ∈ rest, ∀ b ∈ w.head?, b ≤ a) :
    ∀ b ∈ rest.flatten.head?, b ≤ a := by
  induction rest with
  | nil => simp
  | cons w rest ih =>
    cases w with
    | nil =>
      exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    | cons x xs =>
      intro b hb
      exact h (x :: xs) (by simp) b hb

private theorem sorted_cons_tail {a : α} {v : List α} {rest : List (List α)}
    (hs : rest.Pairwise (· ≥ ·)) (hv : ∀ b ∈ v, a < b)
    (hr : ∀ w ∈ rest, ∀ b ∈ w.head?, b ≤ a) :
    (if v.isEmpty then rest else v :: rest).Pairwise (· ≥ ·) := by
  cases v with
  | nil => exact hs
  | cons b v =>
    apply List.pairwise_cons.mpr
    refine ⟨fun w hw => ?_, hs⟩
    cases w with
    | nil => exact (show [] < b :: v from List.Lex.nil).le
    | cons x xs =>
      exact (show x :: xs < b :: v from
        List.Lex.rel ((hr _ hw x (by simp)).trans_lt (hv b (by simp)))).le

private theorem cons_tail_conditions {v : List α} {rest : List (List α)}
    (hv : v.Pairwise (· < ·)) (hne : [] ∉ rest)
    (hr : ∀ w ∈ rest, w.Pairwise (· < ·)) :
    let l := if v.isEmpty then rest else v :: rest
    [] ∉ l ∧ ∀ w ∈ l, w.Pairwise (· < ·) := by
  cases v with
  | nil => exact ⟨hne, hr⟩
  | cons b v =>
    change [] ∉ (b :: v) :: rest ∧ ∀ w ∈ (b :: v) :: rest, w.Pairwise (· < ·)
    refine ⟨?_, fun w hw => ?_⟩
    · simpa using hne
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact hr _ hw

omit [LinearOrder α] in
private theorem cons_tail_perm {v : List α} {l l' : List (List α)} (h : l.Perm l') :
    (if v.isEmpty then l else v :: l).Perm (if v.isEmpty then l' else v :: l') := by
  cases v with
  | nil => exact h
  | cons b v => exact h.cons (b :: v)

omit [LinearOrder α] in
private theorem cons_tail_flatten (v : List α) (l : List (List α)) :
    (if v.isEmpty then l else v :: l).flatten = v ++ l.flatten := by
  cases v <;> rfl

/-- Among interleavings of strictly increasing words, the lexicographically
greatest word is their concatenation in decreasing lexicographic order. -/
theorem IsWordInterleaving.le_flatten_of_sorted {words : List (List α)} {w : List α}
    (h : IsWordInterleaving words w) (l : List (List α)) (hp : words.Perm l)
    (hs : l.Pairwise (· ≥ ·)) (hn : [] ∉ l)
    (hi : ∀ v ∈ l, v.Pairwise (· < ·)) :
    w ≤ l.flatten := by
  classical
  induction h generalizing l with
  | nil =>
    have he : l = [] := List.eq_nil_of_length_eq_zero hp.length_eq.symm
    subst l
    exact le_rfl
  | @cons a v w rest words hperm hw ih =>
    have hrest := hperm.symm.trans hp
    have hav : a :: v ∈ l := hrest.mem_iff.mp (by simp)
    have hv := List.pairwise_cons.mp (hi _ hav)
    cases l with
    | nil => simp at hav
    | cons first ls =>
      cases first with
      | nil => simp at hn
      | cons b t =>
        have hle (s : List α) (hmem : s ∈ (b :: t) :: ls) : s ≤ b :: t := by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs).1 _ hmem
        rcases lt_or_eq_of_le (head_le_of_cons_le (hle _ hav)) with hab | hab
        · exact (show a :: w < (b :: t) ++ ls.flatten from List.Lex.rel hab).le
        subst b
        have hbound {s : List α} (hmem : s ∈ (a :: t) :: ls) :
            ∀ z ∈ s.head?, z ≤ a := fun z hz => head_le_of_le_cons hz (hle s hmem)
        have htail {s : List α} (hmem : s ∈ rest) : s ∈ (a :: t) :: ls :=
          hrest.mem_iff.mp (List.mem_cons_of_mem _ hmem)
        rcases lt_or_eq_of_le (hle _ hav) with hlt | heq
        · let R : List α → List α → Prop := (· ≥ ·)
          let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
          let : IsTrans (List α) R := ⟨fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩
          let sorted := rest.mergeSort (R · ·)
          have hps : sorted.Perm rest := List.mergeSort_perm _ _
          have hsr : sorted.Pairwise R := List.pairwise_mergeSort' R rest
          have hmem {s : List α} (h : s ∈ sorted) : s ∈ (a :: t) :: ls :=
            htail (hps.mem_iff.mp h)
          have hb : ∀ s ∈ sorted, ∀ z ∈ s.head?, z ≤ a := fun s hs => hbound (hmem hs)
          obtain ⟨hne, hinc⟩ := cons_tail_conditions hv.2 (fun h => hn (hmem h))
            (fun s hs => hi s (hmem hs))
          have hboundWord := ih _ (cons_tail_perm hps.symm)
            (sorted_cons_tail hsr hv.1 hb) hne hinc
          rw [cons_tail_flatten] at hboundWord
          apply (List.cons_le_cons a hboundWord).trans
          have ht := (List.pairwise_cons.mp (hi (a :: t) (by simp))).1
          exact (show a :: (v ++ sorted.flatten) < a :: (t ++ ls.flatten) from
            List.Lex.cons (lex_append_lt_of_head_bound (List.lex_cons_iff.mp hlt)
              ht (head_le_flatten_of_head_bound a sorted hb))).le
        · have hv' : v = t := (List.cons.inj heq).2
          subst t
          have e : rest.Perm ls := List.Perm.cons_inv hrest
          have hb : ∀ s ∈ ls, ∀ z ∈ s.head?, z ≤ a :=
            fun s hs => hbound (List.mem_cons_of_mem _ hs)
          obtain ⟨hne, hinc⟩ := cons_tail_conditions hv.2
            (fun h => hn (List.mem_cons_of_mem _ h))
            (fun s hs => hi s (List.mem_cons_of_mem _ hs))
          have hboundWord := ih _ (cons_tail_perm e) (sorted_cons_tail hs.tail hv.1 hb) hne hinc
          rw [cons_tail_flatten] at hboundWord
          exact List.cons_le_cons a hboundWord

private theorem head_le_last_of_increasing (w : List α) (hn : w ≠ [])
    (h : w.Pairwise (· < ·)) : w.head hn ≤ w.getLast hn := by
  cases w with
  | nil => contradiction
  | cons a t =>
    cases t with
    | nil => exact le_rfl
    | cons b t =>
      exact ((List.pairwise_cons.mp h).1 _ (List.getLast_mem (List.cons_ne_nil b t))).le

/-- The maximal increasing runs of the concatenation recover the ordered words. -/
theorem splitBy_lt_flatten_of_sorted (l : List (List α))
    (hs : l.Pairwise (· ≥ ·)) (hn : [] ∉ l) (hi : ∀ v ∈ l, v.Pairwise (· < ·)) :
    l.flatten.splitBy (fun a b => decide (a < b)) = l := by
  apply List.splitBy_flatten hn
  · intro w hw
    exact (hi w hw).isChain.imp (fun _ _ h => decide_eq_true h)
  · apply hs.isChain.imp_of_mem_imp
    intro p q hp hq hpq
    have hpn : p ≠ [] := fun h => hn (h ▸ hp)
    have hqn : q ≠ [] := fun h => hn (h ▸ hq)
    have hhead : q.head hqn ≤ p.head hpn := by
      rw [← List.cons_head_tail hpn, ← List.cons_head_tail hqn] at hpq
      exact head_le_of_cons_le hpq
    exact ⟨hpn, hqn, decide_eq_false (not_lt_of_ge
      (hhead.trans (head_le_last_of_increasing p hpn (hi p hp))))⟩

/-- If each sorted concatenation interleaves the other family, they have
identical ordered lists of increasing words. -/
theorem eq_of_mutual_interleavings {l l' : List (List α)}
    (hs : l.Pairwise (· ≥ ·)) (hs' : l'.Pairwise (· ≥ ·))
    (hn : [] ∉ l) (hn' : [] ∉ l')
    (hi : ∀ v ∈ l, v.Pairwise (· < ·)) (hi' : ∀ v ∈ l', v.Pairwise (· < ·))
    (h : IsWordInterleaving l l'.flatten) (h' : IsWordInterleaving l' l.flatten) : l = l' := by
  have he := le_antisymm (h'.le_flatten_of_sorted l' (List.Perm.refl _) hs' hn' hi')
    (h.le_flatten_of_sorted l (List.Perm.refl _) hs hn hi)
  rw [← splitBy_lt_flatten_of_sorted l hs hn hi, ← splitBy_lt_flatten_of_sorted l' hs' hn' hi', he]

end Langlands.Combinatorics
