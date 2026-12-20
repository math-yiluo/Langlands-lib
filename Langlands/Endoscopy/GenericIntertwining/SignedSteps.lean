import Langlands.Endoscopy.GenericIntertwining.ClassicalLine
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-! # Adjacent exchanges and final reflections in signed inversion order -/

namespace Langlands.Endoscopy.GenericIntertwining.SignedPermutation

open InversionProduct ClassicalTable

variable {m : ℕ}

/-- The initial ordering with all signs positive. -/
def initial (m : ℕ) : SignedPermutation m := ⟨1, fun _ => false⟩

/-- Interchange the positions of the two original blocks, preserving their signs. -/
def exchangeAt (w : SignedPermutation m) (i j : Fin m) : SignedPermutation m :=
  ⟨Equiv.swap (w.perm i) (w.perm j) * w.perm, w.neg⟩

/-- Reverse the sign of one original block without changing its position. -/
def reflectAt (w : SignedPermutation m) (i : Fin m) : SignedPermutation m :=
  ⟨w.perm, fun a => if a = i then !w.neg a else w.neg a⟩

/-- A maximal step in increasing inversion order. The label uses the original
indices. A pair has sum type precisely when its two signs differ. -/
inductive MaximalMove : SignedPermutation m → SignedPermutation m → Root m → Prop
  | exchange (w : SignedPermutation m) (i j : Fin m) (h : i < j)
      (hadj : (w.perm i).val + 1 = (w.perm j).val ∧ w.neg i = true ∨
        (w.perm j).val + 1 = (w.perm i).val ∧ w.neg i = false) :
      MaximalMove (w.exchangeAt i j) w (.inl (⟨(i,j), mem_pairs.mpr h⟩, w.neg i ^^ w.neg j))
  | reflect (w : SignedPermutation m) (i : Fin m)
      (hlast : (w.perm i).val + 1 = m) (hn : w.neg i = true) :
      MaximalMove (w.reflectAt i) w (.inr i)

private theorem exchange_other (w : SignedPermutation m) {i j a b : Fin m} (h : i < j)
    (ha : (w.perm i).val + 1 = (w.perm j).val ∨ (w.perm j).val + 1 = (w.perm i).val)
    (hab : a < b) (hne : (a,b) ≠ (i,j)) (c : Bool) :
    (w.exchangeAt i j).inverted a b c = w.inverted a b c := by
  have h₁ : ¬(w.perm a = w.perm i ∧ w.perm b = w.perm j) := fun e =>
    hne (Prod.ext (w.perm.injective e.1) (w.perm.injective e.2))
  have h₂ : ¬(w.perm a = w.perm j ∧ w.perm b = w.perm i) := by
    rintro ⟨e,f⟩
    have := w.perm.injective e
    have := w.perm.injective f
    omega
  have hcmp : (w.exchangeAt i j).perm b < (w.exchangeAt i j).perm a ↔ w.perm b < w.perm a := by
    simp only [exchangeAt, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> omega
  simp only [inverted, hcmp]
  rfl

private theorem reflect_pairs (w : SignedPermutation m) {i a b : Fin m}
    (hi : (w.perm i).val + 1 = m) (h : a < b) (c : Bool) :
    (w.reflectAt i).inverted a b c = w.inverted a b c := by
  have := w.perm.injective.ne h.ne
  unfold inverted
  by_cases he : w.perm b < w.perm a
  · have hb : b ≠ i := by rintro rfl; omega
    simp [reflectAt, he, hb]
  · have ha : a ≠ i := by rintro rfl; omega
    simp [reflectAt, he, ha]

@[simp] theorem inversions_initial (m : ℕ) : inversions (initial m) = ∅ := by
  ext r
  rcases r with ⟨⟨⟨a,b⟩, h⟩,c⟩ | i
  · have hlt : a < b := mem_pairs.mp h
    simp [inversions, initial, inverted, hlt.not_gt]
  · simp [inversions, initial]

/-- A maximal step adds exactly its label to the inversion set. -/
theorem MaximalMove.inversions_eq {v w : SignedPermutation m} {r : Root m}
    (h : MaximalMove v w r) :
    inversions w = insert r (inversions v) ∧ r ∉ inversions v := by
  cases h with
  | exchange w i j h hadj =>
    have ho := hadj.imp And.left And.left
    have hs (d : Bool) : w.inverted i j d = true ↔ d = (w.neg i ^^ w.neg j) ∨
        (w.exchangeAt i j).inverted i j d = true := by
      rcases hadj with ⟨ha, hn⟩ | ⟨ha, hn⟩
      · have hx : w.perm i < w.perm j := by omega
        simp only [inverted, exchangeAt, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, hx, hx.not_gt, hn]
        cases d <;> cases w.neg j <;> decide
      · have hx : w.perm j < w.perm i := by omega
        simp only [inverted, exchangeAt, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, hx, hx.not_gt, hn]
        cases d <;> cases w.neg j <;> decide
    constructor
    · ext r
      rcases r with ⟨⟨⟨a,b⟩, hab⟩,d⟩ | k
      · by_cases e : (a,b) = (i,j)
        · cases Prod.mk.inj e with
          | intro e₁ e₂ =>
            subst a b
            simpa [inversions] using hs d
        · have hn : (⟨(a,b), hab⟩ : ↥(pairs m)) ≠ ⟨(i,j), mem_pairs.mpr h⟩ :=
            fun h' => e (congrArg Subtype.val h')
          simp [inversions, hn, exchange_other w h ho (mem_pairs.mp hab) e d]
      · simp only [Finset.mem_insert, inversions, Finset.inr_mem_disjSum, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨Or.inr, fun h => h.resolve_left (by simp)⟩
    · simp only [inversions, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_product,
        Finset.mem_attach, Finset.mem_univ, true_and]
      rcases hadj with ⟨ha, hn⟩ | ⟨ha, hn⟩
      · have hx : w.perm i < w.perm j := by omega
        cases hy : w.neg j <;> simp [inverted, exchangeAt, hx, hn, hy]
      · have hx : w.perm j < w.perm i := by omega
        simp [inverted, exchangeAt, hx.not_gt, hn]
  | reflect w i hi hn =>
    constructor
    · ext r
      rcases r with ⟨⟨⟨a,b⟩, h⟩,c⟩ | j
      · simp [inversions, reflect_pairs w hi (mem_pairs.mp h) c]
      · by_cases e : j = i
        · subst j; simp [inversions, hn]
        · simp [inversions, reflectAt, e]
    · simp [inversions, reflectAt, hn]

/-- Every noninitial ordering has a last maximal step. -/
theorem exists_maximalMove (w : SignedPermutation m) (hw : w ≠ initial m) :
    ∃ v r, MaximalMove v w r := by
  classical
  by_cases hn : ∃ i, w.neg i = true
  · let A := Finset.univ.filter (fun i => w.neg i)
    have hA : A.Nonempty := by simpa [A, Finset.Nonempty] using hn
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image A (fun i => w.perm i) hA
    have hni := (Finset.mem_filter.mp hi).2
    by_cases hlast : (w.perm i).val + 1 = m
    · exact ⟨_, _, MaximalMove.reflect w i hlast hni⟩
    let j := w.perm.symm ⟨(w.perm i).val + 1, by omega⟩
    have e : (w.perm i).val + 1 = (w.perm j).val := by simp [j]
    have hnj : w.neg j = false := by
      by_contra! hf
      have := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hf⟩)
      omega
    have hne : i ≠ j := by
      intro hij
      have := congrArg w.perm hij
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, MaximalMove.exchange w i j h (.inl ⟨e, hni⟩)⟩
    · exact ⟨_, _, MaximalMove.exchange w j i h (.inr ⟨e, hnj⟩)⟩
  · push Not at hn
    have hp : w.perm.symm ≠ 1 := by
      intro h
      have he : w.perm = 1 := congrArg Equiv.symm h
      apply hw
      cases w with
      | mk perm neg =>
        have hneg : neg = fun _ => false := funext fun i => by simpa using hn i
        simp_all [initial]
    obtain ⟨a, b, e, h⟩ := GeneralLinear.PositiveSpherical.exists_adjacent_descent hp
    exact ⟨_, _, MaximalMove.exchange w _ _ h (.inr ⟨by simpa using e.symm, by simpa using hn _⟩)⟩

/-- A sequence of maximal steps from the original positive ordering. -/
inductive ReducedPath : SignedPermutation m → List (Root m) → Prop
  | nil : ReducedPath (initial m) []
  | snoc {v w : SignedPermutation m} {r : Root m} {l : List (Root m)}
      (path : ReducedPath v l) (step : MaximalMove v w r) : ReducedPath w (l ++ [r])

theorem ReducedPath.enumerates {w : SignedPermutation m} {l : List (Root m)}
    (h : ReducedPath w l) : l.Nodup ∧ l.toFinset = inversions w := by
  induction h with
  | nil => simp
  | @snoc v w r l path step ih =>
    obtain ⟨e, hn⟩ := step.inversions_eq
    have hnr : r ∉ l := by simpa [← ih.2] using hn
    rw [List.nodup_append_comm]
    simp [ih.1, ih.2, hnr, e]

/-- Existence of an ordering of all signed inversions by maximal steps. -/
theorem exists_reducedPath (w : SignedPermutation m) : ∃ l, ReducedPath w l := by
  by_cases h : w = initial m
  · exact ⟨[], h.symm ▸ ReducedPath.nil⟩
  obtain ⟨v, r, hstep⟩ := exists_maximalMove w h
  have hlt : (inversions v).card < (inversions w).card := by
    rw [hstep.inversions_eq.1, Finset.card_insert_of_notMem hstep.inversions_eq.2]
    omega
  obtain ⟨l, hl⟩ := exists_reducedPath v
  exact ⟨_, hl.snoc hstep⟩
termination_by (inversions w).card

end Langlands.Endoscopy.GenericIntertwining.SignedPermutation
