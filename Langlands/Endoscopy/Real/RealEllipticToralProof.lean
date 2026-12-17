import Langlands.Endoscopy.Real.RealEllipticToralStatement

/-! # The special orthogonal centralizer of the grading -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticFiltration EllipticPosition

namespace EllipticToral

variable {m : ℕ} {Q : Mat m} {i j : Index m}

/-- Only the two axes of the middle plane can share a grade. -/
private theorem same_grade (h : grade i = grade j) :
    i = j ∨ (i = .inl none ∧ j = .inr none) ∨ (i = .inr none ∧ j = .inl none) := by
  rcases j with (_ | j) | (_ | j)
  · rcases middle_pair h (show grade (.inl none : Index m) = 0 from rfl) with e | e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr ⟨e.symm, rfl⟩)
  · exact Or.inl (grade_eq i j h)
  · have hz : grade (.inr none : Index m) = 0 := by
      simp [EllipticFiltration.grade, EllipticWord.level]
    rcases middle_pair (h.trans hz) hz with e | e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inl ⟨e.symm, rfl⟩)
  · have e := grade_eq i.swap j (by
      rw [grade_swap, h]
      simp [EllipticFiltration.grade, EllipticWord.level])
    exact Or.inl (by simpa using congrArg Sum.swap e)

/-- A middle column has only two possible contributions to a pairing. -/
private theorem middle_pairing (hi : EllipticFiltration.Isometry Q)
    (hg : ∀ i j, Q i j ≠ 0 → grade i = grade j) (hz : grade i = 0) (j : Index m) :
    Q (.inl none) i * Q (.inr none) j + Q (.inr none) i * Q (.inl none) j =
      if i.swap = j then 1 else 0 := by
  rw [← hi i j, Finset.sum_eq_add_of_mem (.inl none : Index m) (.inr none)
    (Finset.mem_univ _) (Finset.mem_univ _) (by simp)]
  · rfl
  rintro k _ ⟨hl, hr⟩
  suffices Q k i = 0 by rw [this, zero_mul]
  by_contra h
  exact (middle_pair ((hg k i h).trans hz) (show grade (.inl none : Index m) = 0 from rfl)).elim
    (fun e => hl e.symm) (fun e => hr e.symm)

/-- An isometry supported on the diagonal has a unit on every axis. -/
private theorem diagonal_units (hi : EllipticFiltration.Isometry Q)
    (hs : ∀ i j, Q i j ≠ 0 → i = j) : Monomial 1 Q := by
  have hne (i : Index m) : Q i i ≠ 0 := by
    have he := hi i i.swap
    rw [ite_eq_left rfl] at he
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
    have hn := (mul_ne_zero_iff.mp hk).1
    rwa [hs k i hn] at hn
  refine ⟨fun i => Units.mk0 _ (hne i), ?_⟩
  intro i j
  change Q i j = if i = j then Q i i else 0
  split
  · subst j
    rfl
  · rename_i hij
    by_contra h
    exact hij (hs i j h)

private theorem det_diagonal_isometry (hi : EllipticFiltration.Isometry Q) (hq : Monomial 1 Q) :
    Q.det = 1 := by
  obtain ⟨a, rfl⟩ := diagonal_form hi hq
  rw [Matrix.det_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp [torus]

/-- Exchanging the two axes of the middle plane preserves the pairing but reverses
orientation. A special isometry cannot become diagonal under this row exchange. -/
private theorem no_exchange (hi : EllipticFiltration.Isometry Q) (hd : Q.det = 1)
    (hs : ∀ i j, Q i j ≠ 0 → i = Equiv.swap (.inl none) (.inr none) j) : False := by
  let σ : Equiv.Perm (Index m) := Equiv.swap (.inl none) (.inr none)
  have hσ (k : Index m) : σ k.swap = (σ k).swap := by
    rcases k with (_ | k) | (_ | k) <;> simp [σ, Equiv.swap_apply_def]
  have hi' : EllipticFiltration.Isometry (Q.submatrix σ id) := by
    intro i j
    simp only [Matrix.submatrix_apply, id_eq, hσ]
    exact (Equiv.sum_comp σ (fun k => Q k i * Q k.swap j)).trans (hi i j)
  have h := det_diagonal_isometry hi' (diagonal_units hi' (fun i j hij =>
    σ.injective (hs (σ i) j hij)))
  rw [Matrix.det_permute, hd, show σ.sign = -1 from Equiv.Perm.sign_swap (by simp)] at h
  norm_num at h

end EllipticToral

open EllipticToral

/-- The grade-preserving special isometries act diagonally, including on the zero plane. -/
theorem realEllipticToral : RealEllipticToralStatement := by
  intro m Q hi hd hg
  let l : Index m := .inl none
  let r : Index m := .inr none
  have hl := middle_pairing hi hg (i := l) rfl
  have hr := middle_pairing hi hg (i := r) (by
    simp [r, EllipticFiltration.grade, EllipticWord.level])
  have hac : Q l l * Q r l = 0 := by
    have h := hl l
    rw [ite_eq_right (by simp [l])] at h
    linear_combination h / 2
  have hbd : Q l r * Q r r = 0 := by
    have h := hr r
    rw [ite_eq_right (by simp [r])] at h
    linear_combination h / 2
  have hmix : Q l l * Q r r + Q r l * Q l r = 1 := (hl r).trans (ite_eq_left rfl)
  rcases mul_eq_zero.mp hac with ha | hc
  · rw [ha, zero_mul, zero_add] at hmix
    have hb := (mul_ne_zero_iff.mp (hmix.trans_ne one_ne_zero)).2
    have hd' := (mul_eq_zero.mp hbd).resolve_left hb
    exfalso
    apply no_exchange hi hd
    intro i j hij
    rcases same_grade (hg i j hij) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hij ha)
        (by rintro rfl; exact hij hd')).symm
    · exact (Equiv.swap_apply_right _ _).symm
    · exact (Equiv.swap_apply_left _ _).symm
  · rw [hc, zero_mul, add_zero] at hmix
    have hd' := (mul_ne_zero_iff.mp (hmix.trans_ne one_ne_zero)).2
    have hb := (mul_eq_zero.mp hbd).resolve_right hd'
    apply diagonal_units hi
    intro i j hij
    rcases same_grade (hg i j hij) with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact (hij hb).elim
    · exact (hij hc).elim

end Langlands.Endoscopy.Real
