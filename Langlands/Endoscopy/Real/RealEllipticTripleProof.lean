import Langlands.Endoscopy.Real.RealEllipticTripleStatement

/-! # A principal triple on the paired axes in type D -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticFiltration EllipticKilling EllipticWord EllipticSpin

attribute [local instance 100] LieRing.ofAssociativeRing

namespace EllipticTriple

variable {m : ℕ}

private theorem lowering_sum (i j : Index m) : matrix (nilpotent m) i j =
    (4 * (m : ℂ))⁻¹ * ∑ a ∈ walls m, matrix (paired (row a) (col a)) i j := by
  let L : algebra m →ₗ[ℂ] Mat m := LinearMap.toMatrix'.toLinearMap.comp (algebra m).subtype
  change L (nilpotent m) i j = _
  rw [nilpotent, map_smul, map_sum, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rfl

private theorem lowering_zero {i j : Index m} (h : grade j - grade i ≠ 1) :
    matrix (nilpotent m) i j = 0 := by
  rw [lowering_sum, Finset.sum_eq_zero, mul_zero]
  intro a ha
  have hg := (gap a).trans ((mem_walls a).mp ha)
  have h₁ : ¬ (row a = i ∧ col a = j) := by rintro ⟨rfl,rfl⟩; contradiction
  have h₂ : ¬ ((col a).swap = i ∧ (row a).swap = j) := by
    rintro ⟨rfl,rfl⟩
    rw [grade_swap, grade_swap, neg_sub_neg] at h
    contradiction
  simp [paired, h₁, h₂]

/-- Above the middle, each downward step comes from a single wall.
At the fork the two choices of the lower axis specify different walls. -/
private theorem wall_of_step {i j : Index m} (hg : grade j - grade i = 1) (hj : 0 < grade j) :
    ∃ a ∈ walls m, row a = i ∧ col a = j := by
  suffices ∃ a : Upper m, row a = i ∧ col a = j by
    obtain ⟨a,rfl,rfl⟩ := this
    exact ⟨a, (mem_walls a).mpr ((gap a).symm.trans hg), rfl, rfl⟩
  rcases j with (_ | j) | (_ | j) <;> simp only [EllipticFiltration.grade, level] at hj <;>
    try omega
  rcases i with (_ | i) | (_ | i)
  · exact ⟨(.inr j, false), rfl, rfl⟩
  · simp only [EllipticFiltration.grade, level] at hg
    exact ⟨(.inl ⟨(j,i), show j < i by omega⟩, false), rfl, rfl⟩
  · exact ⟨(.inr j, true), rfl, rfl⟩
  · simp only [EllipticFiltration.grade, level] at hg
    omega

private theorem lowering_pos {i j : Index m} (hg : grade j - grade i = 1) (hj : 0 < grade j) :
    matrix (nilpotent m) i j = (4 * (m : ℂ))⁻¹ := by
  obtain ⟨a,ha,rfl,rfl⟩ := wall_of_step hg hj
  have hn (b : Upper m) : (col b).swap ≠ row a := by
    intro e
    rw [← e, grade_swap] at hg
    have := col_positive b
    omega
  rw [lowering_sum, Finset.sum_eq_single_of_mem a ha]
  · simp [paired, hn]
  intro b hb hne
  have hn' : ¬ (row b = row a ∧ col b = col a) := fun e => hne (root_ext e.1 e.2)
  simp [paired, hn, hn']

private theorem lowering_entry (i j : Index m) : matrix (nilpotent m) i j =
    if grade j - grade i = 1 then
      if 0 < grade j then (4 * (m : ℂ))⁻¹ else -(4 * (m : ℂ))⁻¹
    else 0 := by
  split_ifs with h hj
  · exact lowering_pos h hj
  · rw [skew_entry, lowering_pos] <;> simp only [grade_swap] <;> omega
  exact lowering_zero h

private theorem grade_flip (i : Index m) : grade (EllipticKernel.flip m i) = grade i := by
  rcases i with (_ | i) | (_ | i) <;>
    simp [EllipticKernel.flip, Equiv.swap_apply_def, EllipticFiltration.grade, level]

private theorem lowering_fixed (m : ℕ) : Fixed (nilpotent m) where
  real i j := by rw [lowering_entry]; split_ifs <;> simp
  diagram i j := by rw [lowering_entry, lowering_entry, grade_flip, grade_flip]

/-- Each grade carries total mass one, including the two axes at grade zero. -/
private def mass (d : ℤ) : ℂ := if d = 0 then 2⁻¹ else 1

private theorem mass_neg (d : ℤ) : mass (-d) = mass d := by simp [mass]

private def factor (m : ℕ) (d e : ℤ) : ℂ :=
  mass d * mass e * ((m : ℂ) * (m + 1) - (d : ℂ) * e)

private theorem reflect_factor (m : ℕ) (d e : ℤ) : factor m (-e) (-d) = factor m d e := by
  simp only [factor, mass_neg, Int.cast_neg, neg_mul_neg, mul_comm (mass e), mul_comm (e : ℂ)]

/-- Weighted transpose of the prescribed lowering matrix. -/
private def raising (m : ℕ) : algebra m :=
  ofMatrix (Matrix.of fun i j => (4 * (m : ℂ)) ^ 2 * factor m (grade i) (grade j) *
      matrix (nilpotent m) j i) (by
    intro i j
    rw [Matrix.of_apply, Matrix.of_apply, grade_swap, grade_swap, reflect_factor,
      skew_entry (nilpotent m) j i, mul_neg])

private theorem raising_entry (i j : Index m) : matrix (raising m) i j =
    (4 * (m : ℂ)) ^ 2 * factor m (grade i) (grade j) * matrix (nilpotent m) j i := by
  rw [raising, matrix_ofMatrix, Matrix.of_apply]

private theorem raising_fixed (m : ℕ) : Fixed (raising m) where
  real i j := by
    rw [raising_entry, star_mul, (lowering_fixed m).real, mul_comm (matrix _ _ _)]
    simp [factor, mass, apply_ite star, mul_comm]
  diagram i j := by
    rw [raising_entry, raising_entry, grade_flip, grade_flip, (lowering_fixed m).diagram]

private theorem step_product [NeZero m] (i j : Index m) :
    matrix (raising m) i j * matrix (nilpotent m) j i =
      if grade i - grade j = 1 then factor m (grade i) (grade j) else 0 := by
  rw [raising_entry, lowering_entry]
  have h : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  split_ifs <;> first | simp only [mul_zero] | field_simp

private theorem mass_positive (m : ℕ) (d : ℤ) (hd : 0 < d) (hm : d ≤ m) :
    (∑ i : Index m, if grade i = d then mass d else 0) = 1 := by
  let j : Fin m := ⟨((m : ℤ) - d).toNat, by omega⟩
  have hj : (m : ℤ) - j.val = d := by dsimp [j]; omega
  rw [Finset.sum_eq_single_of_mem (.inl (some j)) (Finset.mem_univ _)]
  · rw [ite_eq_left (show grade (.inl (some j) : Index m) = d from hj), mass, ite_eq_right hd.ne']
  intro i _ hi
  exact ite_eq_right fun h => hi (EllipticPosition.grade_eq i j (h.trans hj.symm))

private theorem mass_sum (m : ℕ) (d : ℤ) (hl : -(m : ℤ) ≤ d) (hu : d ≤ m) :
    (∑ i : Index m, if grade i = d then mass d else 0) = 1 := by
  rcases lt_trichotomy 0 d with h | h | h
  · exact mass_positive m d h hu
  · subst d
    have hn (j : Fin m) : (m : ℤ) - j.val ≠ 0 := by omega
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp only [EllipticFiltration.grade, level, neg_eq_zero, hn, ite_false, Finset.sum_const_zero]
    norm_num [mass]
  · rw [← mass_positive m (-d) (by omega) (by omega)]
    refine Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun i => ?_
    change (if grade i = d then mass d else 0) = if grade i.swap = -d then mass (-d) else 0
    simp only [grade_swap, neg_inj, mass_neg]

/-- Only grade `d-1` contributes to the diagonal of the forward product.
At the bottom of the chain the polynomial itself vanishes. -/
private theorem forward_diag [NeZero m] (i : Index m) :
    (matrix (raising m) * matrix (nilpotent m)) i i =
      mass (grade i) * ((m : ℂ) * (m + 1) - (grade i : ℂ) * (grade i - 1 : ℂ)) := by
  rw [Matrix.mul_apply]
  simp_rw [step_product]
  have hl := EllipticPosition.grade_le i.swap
  rw [grade_swap] at hl
  have hu := EllipticPosition.grade_le i
  by_cases h : grade i = -(m : ℤ)
  · rw [Finset.sum_eq_zero, h, Int.cast_neg, Int.cast_natCast]
    · ring
    intro j _
    have hj := EllipticPosition.grade_le j.swap
    rw [grade_swap] at hj
    exact ite_eq_right (by omega)
  conv_rhs =>
    rw [← one_mul (mass _ * _)]
    lhs
    rw [← mass_sum m (grade i - 1) (by omega) (by omega)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : grade j = grade i - 1
  · rw [ite_eq_left (by omega), ite_eq_left hj, factor, hj, Int.cast_sub, Int.cast_one]
    ring
  rw [ite_eq_right (by omega), ite_eq_right hj, zero_mul]

private theorem product_reverse (X Y : algebra m) (i j : Index m) :
    (matrix X * matrix Y) i j = (matrix Y * matrix X) j.swap i.swap := by
  unfold EllipticKilling.matrix
  rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul]
  exact reverse_product X.property Y.property i j

private theorem commutator_diag [NeZero m] (i : Index m) :
    matrix ⁅raising m, nilpotent m⁆ i i = 2 * (grade i : ℂ) := by
  rw [matrix_lie, Matrix.sub_apply, product_reverse (nilpotent m), forward_diag,
    forward_diag, grade_swap, mass_neg, Int.cast_neg]
  by_cases h : grade i = 0
  · simp [h]
  rw [mass, ite_eq_right h]
  ring

private theorem forward_zero {i j : Index m} (h : grade i ≠ grade j) :
    (matrix (raising m) * matrix (nilpotent m)) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [raising_entry]
  by_cases hik : grade i - grade k = 1
  · rw [lowering_zero (i := k) (j := j) (by omega), mul_zero]
  rw [lowering_zero hik, mul_zero, zero_mul]

private theorem commutator [NeZero m] : ⁅raising m, nilpotent m⁆ = grading m := by
  apply matrix_injective
  rw [matrix_grading]
  ext i j
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, commutator_diag]
  rw [Matrix.diagonal_apply_ne _ he]
  by_cases h : grade i = grade j
  · have hij : i = j.swap := by
      rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
        simp [EllipticFiltration.grade, level] at * <;> omega
    subst i
    apply neg_eq_self.mp
    simpa only [Sum.swap_swap] using (skew_entry ⁅raising m, nilpotent m⁆ j.swap j).symm
  rw [matrix_lie, Matrix.sub_apply, forward_zero h, product_reverse (nilpotent m),
    forward_zero (i := j.swap) (j := i.swap) (by rw [grade_swap, grade_swap]; omega), sub_zero]

private theorem raise_weight (m : ℕ) : ⁅grading m, raising m⁆ = (2 : ℕ) • raising m := by
  apply matrix_injective
  rw [show matrix ((2 : ℕ) • raising m) = (2 : ℕ) • matrix (raising m) from
    map_nsmul LinearMap.toMatrix' 2 (raising m).val]
  ext i j
  rw [bracket, Matrix.smul_apply, two_smul]
  by_cases h : grade i - grade j = 1
  · rw [h, Int.cast_one, mul_one, two_mul]
  rw [raising_entry, lowering_zero h, mul_zero, mul_zero, add_zero]

private theorem lower_weight (m : ℕ) : ⁅grading m, nilpotent m⁆ = -((2 : ℕ) • nilpotent m) := by
  apply matrix_injective
  rw [show matrix (-((2 : ℕ) • nilpotent m)) = -((2 : ℕ) • matrix (nilpotent m)) by
    change LinearMap.toMatrix' (-((2 : ℕ) • (nilpotent m).val)) = _
    rw [map_neg, map_nsmul]; rfl]
  ext i j
  rw [bracket, Matrix.neg_apply, Matrix.smul_apply, two_smul]
  by_cases h : grade j - grade i = 1
  · rw [show grade i - grade j = -1 by omega, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
      neg_mul, two_mul]
  rw [lowering_zero h, mul_zero, add_zero, neg_zero]

private theorem grading_ne (m : ℕ) [NeZero m] : grading m ≠ 0 := by
  let i : Index m := .inl (some 0)
  intro h
  have he : matrix (grading m) i i = 0 := by rw [h]; rfl
  rw [matrix_grading, Matrix.diagonal_apply_eq] at he
  have hm := NeZero.ne m
  simp [i, EllipticFiltration.grade, level, hm] at he

end EllipticTriple

open EllipticTriple

theorem realEllipticTriple : RealEllipticTripleStatement := by
  intro m hm
  exact ⟨raising m, ⟨grading_ne m, commutator, raise_weight m, lower_weight m⟩,
    raising_fixed m, lowering_fixed m⟩

end Langlands.Endoscopy.Real
