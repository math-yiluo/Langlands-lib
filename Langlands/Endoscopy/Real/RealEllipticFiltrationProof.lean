import Langlands.Endoscopy.Real.RealEllipticFiltrationStatement

/-! # Support under a simple reflection in type D -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin

namespace EllipticFiltration

variable {m : ℕ} {a : Upper m} {i j : Index m}

private theorem grade_ne_of_away (h : i ≠ j) (h' : i ≠ j.swap) : grade i ≠ grade j := by
  rcases i with (⟨⟩ | i) | (⟨⟩ | i) <;> rcases j with (⟨⟩ | j) | (⟨⟩ | j) <;>
    simp [grade, EllipticWord.level] at * <;> omega

private theorem col_pos (a : Upper m) : 0 < grade (col a) := by
  simp only [col, grade, EllipticWord.level]
  omega

/-- A fixed axis lies outside the grades of both transpositions, even when
both middle axes are moved. -/
private theorem switch_cases (hg : grade (col a) - grade (row a) = 1) (i : Index m) :
    (i = row a ∧ switch a i = col a) ∨
    (i = col a ∧ switch a i = row a) ∨
    (i = (row a).swap ∧ switch a i = (col a).swap) ∨
    (i = (col a).swap ∧ switch a i = (row a).swap) ∨
    (switch a i = i ∧ grade i ≠ grade (row a) ∧ grade i ≠ grade (col a) ∧
      grade i ≠ grade (row a).swap ∧ grade i ≠ grade (col a).swap) := by
  have hn (x : Index m) : x ≠ x.swap := by cases x <;> simp
  have hrc : row a ≠ (col a).swap := by
    intro e
    rw [e, grade_swap] at hg
    omega
  have hcr : col a ≠ (row a).swap := by
    intro e
    rw [e, grade_swap] at hg
    omega
  simp only [switch, Equiv.Perm.mul_apply]
  by_cases hr : i = row a
  · left
    exact ⟨hr, by rw [hr, Equiv.swap_apply_of_ne_of_ne (hn _) hrc, Equiv.swap_apply_left]⟩
  right
  by_cases hc : i = col a
  · left
    exact ⟨hc, by rw [hc, Equiv.swap_apply_of_ne_of_ne hcr (hn _), Equiv.swap_apply_right]⟩
  right
  by_cases hr' : i = (row a).swap
  · left
    exact ⟨hr', by rw [hr', Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hrc.symm (hn _).symm]⟩
  right
  by_cases hc' : i = (col a).swap
  · left
    exact ⟨hc', by rw [hc', Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (hn _).symm hcr.symm]⟩
  right
  exact ⟨by rw [Equiv.swap_apply_of_ne_of_ne hr' hc', Equiv.swap_apply_of_ne_of_ne hr hc],
    grade_ne_of_away hr hr', grade_ne_of_away hc hc',
    grade_ne_of_away hr' (by simpa using hr), grade_ne_of_away hc' (by simpa using hc)⟩

/-- The only loss of strict order besides the two transposed pairs can occur
between the opposite axes of grades `-1` and `1` at the fork. -/
private theorem exceptional_pairs (hg : grade (col a) - grade (row a) = 1)
    (hij : grade i < grade j) (hs : grade (switch a j) ≤ grade (switch a i)) :
    (i = row a ∧ j = col a) ∨ (i = (col a).swap ∧ j = (row a).swap) ∨
    (i = (col a).swap ∧ j = col a ∧ grade (row a) = 0) := by
  have hp := col_pos a
  rcases switch_cases hg i with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ |
      ⟨hi, hir, hic, hir', hic'⟩ <;>
    rcases switch_cases hg j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ |
      ⟨hj, hjr, hjc, hjr', hjc'⟩ <;>
    simp only [hi, hj, grade_swap, true_and, or_true, true_or] at * <;> omega

end EllipticFiltration

open EllipticFiltration

theorem realEllipticFiltration : RealEllipticFiltrationStatement := by
  intro m a ha A hl ho hz i j hne
  have hg := (gap a).trans ha
  have hij : grade i < grade j := by
    by_contra! h
    exact hne (hl i j (by simp only [Pi.neg_apply]; omega))
  have hne' : i ≠ j := ne_of_apply_ne grade hij.ne
  rw [Matrix.sub_apply, Matrix.one_apply_ne hne', sub_zero] at hne
  by_contra! hs
  rcases exceptional_pairs hg hij hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hr⟩
  · exact hne hz
  · exact hne (ho.mirror_zero hl hg hz)
  · exact hne (ho.opposite_zero hl hr (by omega) hz)

end Langlands.Endoscopy.Real
