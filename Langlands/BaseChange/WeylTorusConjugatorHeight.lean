import Langlands.BaseChange.WeylTorusHeight
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.BaseChange.OrdinaryWeylDifferential

/-! # Conjugator heights modulo a rational maximal torus

For a regular point `t` of a rational maximal torus `T` of `GL_n(F)` and any `x`, some `s ∈ T`
satisfies `σ(s x) ≤ C (1 + σ(x⁻¹ t x) + |log |D(t)||)` with `C` depending only on `T`
(`exists_conjugator_matrixHeight_le`). The proof works in a splitting field with its spectral
norm: Galois conjugation makes row-norm ratios constant on classes of conjugate eigenvalues, a
polynomial in a generator of the centralizer rescales the rows, and Lagrange interpolation bounds
the inverse by the discriminant. -/

noncomputable section

namespace Langlands.BaseChange.WeylTorus

open HarishChandraSchwartz JacquetLanglands GeneralLinear Matrix _root_.Polynomial

universe u

section Algebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- An intertwining relation `w G = D w` passes to polynomial expressions in `G` and `D`. -/
theorem mul_aeval_eq_of_mul_eq {S : Type*} [CommRing S] [Algebra R S]
    {w G D : Matrix (Fin n) (Fin n) S} (h : w * G = D * w)
    (P : R[X]) : w * aeval G P = aeval D P * w := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact (Algebra.commutes a w).symm
  | add p r hp hr => rw [map_add, map_add, mul_add, add_mul, hp, hr]
  | monomial k a ih =>
    have hG : aeval G (C a * X ^ (k + 1)) = aeval G (C a * X ^ k) * G := by
      rw [pow_succ, ← mul_assoc, map_mul _ (C a * X ^ k) X, aeval_X]
    have hD : aeval D (C a * X ^ (k + 1)) = aeval D (C a * X ^ k) * D := by
      rw [pow_succ, ← mul_assoc, map_mul _ (C a * X ^ k) X, aeval_X]
    rw [hG, hD, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc]

/-- Polynomials act on diagonal matrices entrywise. -/
theorem aeval_diagonal {S : Type*} [CommRing S] [Algebra R S] (d : Fin n → S) (P : R[X]) :
    aeval (diagonal d) P = diagonal fun i => aeval (d i) P := by
  have h := aeval_algHom_apply (Matrix.diagonalAlgHom R (n := Fin n) (α := S)) d P
  rw [Matrix.diagonalAlgHom_apply] at h
  rw [h, Matrix.diagonalAlgHom_apply, aeval_pi]
  rfl

/-- The numerator `∏_{l ≠ j} (X - λ_l)` of the `j`-th Lagrange basis polynomial. -/
def lagrangeNumerator (lam : Fin n → R) (j : Fin n) : R[X] :=
  ∏ l ∈ Finset.univ.erase j, (X - C (lam l))

theorem aeval_lagrangeNumerator_of_ne (lam : Fin n → R) {i j : Fin n} (h : i ≠ j) :
    aeval (lam i) (lagrangeNumerator lam j) = 0 := by
  rw [lagrangeNumerator, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩) (by simp)

theorem aeval_lagrangeNumerator_self (lam : Fin n → R) (j : Fin n) :
    aeval (lam j) (lagrangeNumerator lam j) = ∏ l ∈ Finset.univ.erase j, (lam j - lam l) := by
  simp [lagrangeNumerator, map_prod]

/-- If `w G w⁻¹ = diag(λ)`, the `j`-th Lagrange numerator of `G` is the outer product
`w⁻¹ e_j p_j(λ_j) e_jᵀ w`. Over a field it has rank one when `p_j(λ_j) ≠ 0`. -/
theorem aeval_lagrangeNumerator_apply (w : GL (Fin n) R) {G : Matrix (Fin n) (Fin n) R}
    {lam : Fin n → R} (h : (w : Matrix (Fin n) (Fin n) R) * G = diagonal lam * w)
    (j a b : Fin n) :
    aeval G (lagrangeNumerator lam j) a b =
      (w⁻¹ : GL (Fin n) R).val a j * aeval (lam j) (lagrangeNumerator lam j) * w.val j b := by
  have h1 := mul_aeval_eq_of_mul_eq h (lagrangeNumerator lam j)
  have h2 : aeval G (lagrangeNumerator lam j) = (w⁻¹ : GL (Fin n) R).val *
      (diagonal fun i => aeval (lam i) (lagrangeNumerator lam j)) * w.val := by
    rw [← aeval_diagonal, mul_assoc, ← h1, ← mul_assoc, Units.inv_mul, one_mul]
  rw [h2, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_diagonal]
  · intro i _ hij
    rw [Matrix.mul_diagonal, aeval_lagrangeNumerator_of_ne lam hij, mul_zero, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end Algebra

section Normed

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {n : ℕ} [Nonempty (Fin n)]

/-- The largest absolute value of an entry in a row of a square matrix. -/
def rowNorm (A : Matrix (Fin n) (Fin n) E) (j : Fin n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun b => ‖A j b‖

omit [IsUltrametricDist E] in
theorem norm_le_rowNorm (A : Matrix (Fin n) (Fin n) E) (j b : Fin n) : ‖A j b‖ ≤ rowNorm A j :=
  Finset.le_sup' (fun b => ‖A j b‖) (Finset.mem_univ b)

omit [IsUltrametricDist E] in
theorem exists_rowNorm_eq (A : Matrix (Fin n) (Fin n) E) (j : Fin n) :
    ∃ b, rowNorm A j = ‖A j b‖ := by
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun b => ‖A j b‖
  exact ⟨b, hb⟩

omit [IsUltrametricDist E] in
theorem rowNorm_pos (w : GL (Fin n) E) (j : Fin n) : 0 < rowNorm (w : Matrix (Fin n) (Fin n) E) j := by
  obtain ⟨b, hb⟩ := exists_rowNorm_eq (w : Matrix (Fin n) (Fin n) E) j
  rw [hb]
  by_contra hle
  have hz : ∀ c, (w : Matrix (Fin n) (Fin n) E) j c = 0 := fun c =>
    norm_le_zero_iff.mp ((hb ▸ norm_le_rowNorm _ j c).trans (not_lt.mp hle))
  have hI := congrArg (fun M : Matrix (Fin n) (Fin n) E => M j j) w.mul_inv
  simp only [Matrix.mul_apply, hz, zero_mul, Finset.sum_const_zero, Matrix.one_apply_eq] at hI
  exact zero_ne_one hI

/-- Entries of a product with an ultrametric bound. -/
theorem norm_mul_apply_le (A B : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    ‖(A * B) i j‖ ≤ rowNorm A i * HarishChandraSchwartz.entryNorm B := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg ((norm_nonneg _).trans (norm_le_rowNorm A i i)) (HarishChandraSchwartz.entryNorm_nonneg B))
    fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_rowNorm A i k) (HarishChandraSchwartz.norm_le_entryNorm B k j) (norm_nonneg _)
    ((norm_nonneg _).trans (norm_le_rowNorm A i i))

/-- A diagonal conjugate has its eigenvalues bounded by the entries. -/
theorem norm_eigenvalue_le (w : GL (Fin n) E) (G : Matrix (Fin n) (Fin n) E) (lam : Fin n → E)
    (h : (w : Matrix (Fin n) (Fin n) E) * G = diagonal lam * (w : Matrix (Fin n) (Fin n) E))
    (j : Fin n) : ‖lam j‖ ≤ HarishChandraSchwartz.entryNorm G := by
  obtain ⟨b, hb⟩ := exists_rowNorm_eq (w : Matrix (Fin n) (Fin n) E) j
  have hpos := rowNorm_pos w j
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) E => M j b) h
  simp only [Matrix.diagonal_mul] at he
  have hle := norm_mul_apply_le (w : Matrix (Fin n) (Fin n) E) G j b
  rw [he, norm_mul, ← hb] at hle
  exact le_of_mul_le_mul_right (by linarith [hle]) hpos

theorem entryNorm_sub_algebraMap_le (G : Matrix (Fin n) (Fin n) E) {c : E}
    (hc : ‖c‖ ≤ HarishChandraSchwartz.entryNorm G) :
    HarishChandraSchwartz.entryNorm (G - algebraMap E _ c) ≤ HarishChandraSchwartz.entryNorm G := by
  refine HarishChandraSchwartz.entryNorm_le fun i k => ?_
  rw [Matrix.sub_apply, Matrix.algebraMap_matrix_apply]
  split_ifs
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact HarishChandraSchwartz.norm_le_entryNorm G i k
    · simpa using hc
  · rw [sub_zero]
    exact HarishChandraSchwartz.norm_le_entryNorm G i k

theorem entryNorm_aeval_prod_le (G : Matrix (Fin n) (Fin n) E) (lam : Fin n → E)
    (hlam : ∀ l, ‖lam l‖ ≤ HarishChandraSchwartz.entryNorm G) (s : Finset (Fin n)) :
    HarishChandraSchwartz.entryNorm (aeval G (∏ l ∈ s, (X - C (lam l)))) ≤
      HarishChandraSchwartz.entryNorm G ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HarishChandraSchwartz.entryNorm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, pow_succ']
    refine (HarishChandraSchwartz.entryNorm_mul_le _ _).trans
      (mul_le_mul ?_ ih (HarishChandraSchwartz.entryNorm_nonneg _)
        (HarishChandraSchwartz.entryNorm_nonneg G))
    rw [map_sub, aeval_X, aeval_C]
    exact entryNorm_sub_algebraMap_le G (hlam a)

/-- Lagrange projector bound: the `j`-th column of `w⁻¹`, scaled by the `j`-th row norm of `w`
and by `∏_{l ≠ j} |λ_j - λ_l|`, is bounded by a power of the entries of `G`. -/
theorem norm_inv_mul_prod_mul_rowNorm_le (w : GL (Fin n) E) {G : Matrix (Fin n) (Fin n) E}
    {lam : Fin n → E} (h : (w : Matrix (Fin n) (Fin n) E) * G = diagonal lam * w) (a j : Fin n) :
    ‖(w⁻¹ : GL (Fin n) E).val a j‖ * ‖∏ l ∈ Finset.univ.erase j, (lam j - lam l)‖ *
        rowNorm (w : Matrix (Fin n) (Fin n) E) j ≤
      HarishChandraSchwartz.entryNorm G ^ (n - 1) := by
  obtain ⟨b, hb⟩ := exists_rowNorm_eq (w : Matrix (Fin n) (Fin n) E) j
  have hlam : ∀ l, ‖lam l‖ ≤ HarishChandraSchwartz.entryNorm G :=
    norm_eigenvalue_le w G lam h
  have he := aeval_lagrangeNumerator_apply w h j a b
  rw [aeval_lagrangeNumerator_self] at he
  rw [hb, ← norm_mul, ← norm_mul, ← he]
  refine (HarishChandraSchwartz.norm_le_entryNorm _ a b).trans ?_
  have := entryNorm_aeval_prod_le G lam hlam (Finset.univ.erase j)
  rwa [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at this

omit [IsUltrametricDist E] in
theorem rowNorm_eq_mul_of_apply_eq {A B : Matrix (Fin n) (Fin n) E} {i j : Fin n} (c : E)
    (h : ∀ b, A i b = c * B j b) : rowNorm A i = ‖c‖ * rowNorm B j := by
  apply le_antisymm
  · obtain ⟨b, hb⟩ := exists_rowNorm_eq A i
    rw [hb, h, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_rowNorm B j b) (norm_nonneg c)
  · obtain ⟨b, hb⟩ := exists_rowNorm_eq B j
    rw [hb, ← norm_mul, ← h]
    exact norm_le_rowNorm A i b

omit [IsUltrametricDist E] in
theorem rowNorm_nonneg (A : Matrix (Fin n) (Fin n) E) (j : Fin n) : 0 ≤ rowNorm A j :=
  (norm_nonneg _).trans (norm_le_rowNorm A j j)

omit [IsUltrametricDist E] in
theorem rowNorm_le_entryNorm (A : Matrix (Fin n) (Fin n) E) (j : Fin n) :
    rowNorm A j ≤ HarishChandraSchwartz.entryNorm A := by
  obtain ⟨b, hb⟩ := exists_rowNorm_eq A j
  rw [hb]
  exact HarishChandraSchwartz.norm_le_entryNorm A j b

/-- Every row of an invertible matrix has norm at least the inverse of its Waldspurger norm. -/
theorem one_le_rowNorm_mul_glNorm (w : GL (Fin n) E) (j : Fin n) :
    1 ≤ rowNorm (w : Matrix (Fin n) (Fin n) E) j * glNorm w := by
  have hI := congrArg (fun M : Matrix (Fin n) (Fin n) E => M j j) w.mul_inv
  simp only [Matrix.one_apply_eq] at hI
  have hle := norm_mul_apply_le (w : Matrix (Fin n) (Fin n) E) ((w⁻¹ : GL (Fin n) E) :
    Matrix (Fin n) (Fin n) E) j j
  rw [hI, norm_one] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (rowNorm_nonneg _ j))

omit [IsUltrametricDist E] in
/-- The eigenvalues in a diagonalization of an invertible matrix are nonzero, and their
inverses diagonalize the inverse. -/
theorem mul_inv_eq_diagonal_inv_mul (w G : GL (Fin n) E) {lam : Fin n → E}
    (h : (w : Matrix (Fin n) (Fin n) E) * G = diagonal lam * w) :
    (∀ l, lam l ≠ 0) ∧ (w : Matrix (Fin n) (Fin n) E) * (G⁻¹ : GL (Fin n) E) =
      diagonal (fun l => (lam l)⁻¹) * w := by
  have hne : ∀ l, lam l ≠ 0 := by
    intro l hl
    have hpos := rowNorm_pos (w * G) l
    obtain ⟨b, hb⟩ := exists_rowNorm_eq ((w * G : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) l
    rw [hb] at hpos
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) E => M l b) h
    simp only [Matrix.diagonal_mul, hl, zero_mul] at he
    rw [Units.val_mul, he, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hne, ?_⟩
  have h1 : diagonal (fun l => (lam l)⁻¹) * diagonal lam = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    exact inv_mul_cancel₀ (hne l)
  calc (w : Matrix (Fin n) (Fin n) E) * (G⁻¹ : GL (Fin n) E)
      = diagonal (fun l => (lam l)⁻¹) * (diagonal lam * w) * (G⁻¹ : GL (Fin n) E) := by
        rw [← mul_assoc, h1, one_mul]
    _ = diagonal (fun l => (lam l)⁻¹) * ((w : Matrix (Fin n) (Fin n) E) * G) *
        (G⁻¹ : GL (Fin n) E) := by rw [h]
    _ = diagonal (fun l => (lam l)⁻¹) * w := by
        rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- The discriminant `∏_{a ≠ b} (1 - λ_a/λ_b)` is bounded by a power of the norm of `G` times the
Lagrange denominator at any node. -/
theorem norm_prod_offDiag_le (w G : GL (Fin n) E) {lam : Fin n → E}
    (h : (w : Matrix (Fin n) (Fin n) E) * G = diagonal lam * w) (j : Fin n) :
    ‖∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - lam p.1 / lam p.2)‖ ≤
      glNorm G ^ (3 * n ^ 2) * ‖∏ l ∈ Finset.univ.erase j, (lam j - lam l)‖ := by
  classical
  obtain ⟨hne, hinv⟩ := mul_inv_eq_diagonal_inv_mul w G h
  set H := glNorm G with hHdef
  have hH : 1 ≤ H := one_le_glNorm G
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hlam : ∀ l, ‖lam l‖ ≤ H := fun l =>
    (norm_eigenvalue_le w G lam h l).trans (le_max_left _ _)
  have hlinv : ∀ l, ‖(lam l)⁻¹‖ ≤ H := fun l =>
    (norm_eigenvalue_le w (G⁻¹ : GL (Fin n) E) _ hinv l).trans (le_max_right _ _)
  have hfac : ∀ a b, ‖1 - lam a / lam b‖ ≤ H ^ 2 := by
    intro a b
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_one]
      nlinarith
    · rw [norm_neg, div_eq_mul_inv, norm_mul, sq]
      exact mul_le_mul (hlam a) (hlinv b) (norm_nonneg _) hH0
  have hfacj : ∀ b, ‖1 - lam j / lam b‖ ≤ H * ‖lam j - lam b‖ := by
    intro b
    have he : 1 - lam j / lam b = (lam b)⁻¹ * (lam b - lam j) := by
      field_simp [hne b]
    rw [he, norm_mul, ← norm_neg (lam b - lam j), neg_sub]
    exact mul_le_mul_of_nonneg_right (hlinv b) (norm_nonneg _)
  set S := (Finset.univ : Finset (Fin n)).offDiag
  have hcard : ∀ P : Fin n × Fin n → Prop, [DecidablePred P] → (S.filter P).card ≤ n ^ 2 := by
    intro P _
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
    exact Nat.sub_le _ _
  have hbij : ∏ p ∈ S.filter (fun p : Fin n × Fin n => p.1 = j), ‖lam j - lam p.2‖ =
      ∏ l ∈ Finset.univ.erase j, ‖lam j - lam l‖ := by
    refine Finset.prod_nbij' (fun p => p.2) (fun l => (j, l)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact fun h2 => hp.1 (hp.2.trans h2.symm)
    · intro l hl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
      simp only [S, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, and_true]
      exact fun h2 => hl h2.symm
    · intro p hp
      simp only [S, Finset.mem_filter] at hp
      exact Prod.ext hp.2.symm rfl
    · intro l _
      rfl
    · intro p _
      rfl
  have h1 : ∏ p ∈ S.filter (fun p : Fin n × Fin n => p.1 = j), ‖1 - lam p.1 / lam p.2‖ ≤
      H ^ (n ^ 2) * ∏ l ∈ Finset.univ.erase j, ‖lam j - lam l‖ := by
    calc _ ≤ ∏ p ∈ S.filter (fun p : Fin n × Fin n => p.1 = j), (H * ‖lam j - lam p.2‖) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
          exact hfacj p.2
      _ = H ^ (S.filter (fun p : Fin n × Fin n => p.1 = j)).card *
          ∏ l ∈ Finset.univ.erase j, ‖lam j - lam l‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hbij]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH (hcard _))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have h2 : ∏ p ∈ S.filter (fun p : Fin n × Fin n => ¬p.1 = j), ‖1 - lam p.1 / lam p.2‖ ≤
      H ^ (2 * n ^ 2) := by
    calc _ ≤ ∏ p ∈ S.filter (fun p : Fin n × Fin n => ¬p.1 = j), H ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => hfac p.1 p.2
      _ = H ^ (2 * (S.filter (fun p : Fin n × Fin n => ¬p.1 = j)).card) := by
          rw [Finset.prod_const, ← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hH (Nat.mul_le_mul_left 2 (hcard _))
  rw [norm_prod, ← Finset.prod_filter_mul_prod_filter_not S (fun p : Fin n × Fin n => p.1 = j),
    norm_prod]
  calc _ ≤ (H ^ (n ^ 2) * ∏ l ∈ Finset.univ.erase j, ‖lam j - lam l‖) * H ^ (2 * n ^ 2) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (pow_nonneg hH0 _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    _ = _ := by ring

/-- Combined column bound: `|w⁻¹_{aj}| · ρ_j(w) · |D| ≤ ‖G‖^(3n² + n)`. -/
theorem norm_inv_mul_rowNorm_mul_disc_le (w G : GL (Fin n) E) {lam : Fin n → E}
    (h : (w : Matrix (Fin n) (Fin n) E) * G = diagonal lam * w) (a j : Fin n) :
    ‖(w⁻¹ : GL (Fin n) E).val a j‖ * rowNorm (w : Matrix (Fin n) (Fin n) E) j *
        ‖∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - lam p.1 / lam p.2)‖ ≤
      glNorm G ^ (3 * n ^ 2 + n) := by
  have h1 := norm_prod_offDiag_le w G h j
  have h2 := norm_inv_mul_prod_mul_rowNorm_le w h a j
  have hH : 1 ≤ glNorm G := one_le_glNorm G
  have hE : HarishChandraSchwartz.entryNorm (G : Matrix (Fin n) (Fin n) E) ^ (n - 1) ≤
      glNorm G ^ n :=
    (pow_le_pow_left₀ (HarishChandraSchwartz.entryNorm_nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ hH (Nat.sub_le n 1))
  have hr := rowNorm_nonneg (w : Matrix (Fin n) (Fin n) E) j
  calc _ ≤ ‖(w⁻¹ : GL (Fin n) E).val a j‖ * rowNorm (w : Matrix (Fin n) (Fin n) E) j *
        (glNorm G ^ (3 * n ^ 2) * ‖∏ l ∈ Finset.univ.erase j, (lam j - lam l)‖) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) hr)
    _ = glNorm G ^ (3 * n ^ 2) * (‖(w⁻¹ : GL (Fin n) E).val a j‖ *
        ‖∏ l ∈ Finset.univ.erase j, (lam j - lam l)‖ * rowNorm (w : Matrix (Fin n) (Fin n) E) j) := by
        ring
    _ ≤ glNorm G ^ (3 * n ^ 2) * glNorm G ^ n :=
        mul_le_mul_of_nonneg_left (h2.trans hE) (pow_nonneg (zero_le_one.trans hH) _)
    _ = _ := by rw [pow_add]

end Normed

section Frame

variable {E : Type*} [Field E] {n : ℕ}

/-- If `Q' A = diag(e) Q'` and `q A = diag(d) q` with `d` injective, then the `i`-th row of `Q'`
is a multiple of the `j`-th row of `q` whenever `e i = d j`. -/
theorem apply_eq_mul_of_mul_eq_diagonal_mul (q : GL (Fin n) E)
    {A Q' : Matrix (Fin n) (Fin n) E} {d e : Fin n → E} (hd : Function.Injective d)
    (hq : (q : Matrix (Fin n) (Fin n) E) * A = diagonal d * q) (hQ : Q' * A = diagonal e * Q')
    {i j : Fin n} (hij : e i = d j) (b : Fin n) :
    Q' i b = (Q' * (q⁻¹ : GL (Fin n) E).val) i j * q.val j b := by
  set U := Q' * (q⁻¹ : GL (Fin n) E).val with hUdef
  have hQU : Q' = U * q.val := by
    rw [hUdef, mul_assoc, Units.inv_mul, mul_one]
  have hU : U * diagonal d = diagonal e * U := by
    have hdq : diagonal d = q.val * A * (q⁻¹ : GL (Fin n) E).val := by
      rw [hq, mul_assoc, Units.mul_inv, mul_one]
    rw [hdq, hUdef]
    simp only [← mul_assoc]
    rw [mul_assoc Q', Units.inv_mul, mul_one, hQ]
  have hzero : ∀ k, k ≠ j → U i k = 0 := by
    intro k hk
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i k) hU
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    rw [hij] at he
    have hz : U i k * (d k - d j) = 0 := by rw [mul_sub, he, mul_comm, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hd.ne hk))
  calc Q' i b = (U * q.val) i b := by rw [← hQU]
    _ = U i j * q.val j b := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk => by rw [hzero k hk, zero_mul])
        (fun hj => absurd (Finset.mem_univ j) hj)]

end Frame

section Galois

variable {F E : Type*} [Field F] [NormedField E] [Algebra F E] {n : ℕ} [Nonempty (Fin n)]

/-- Galois conjugate eigenvalues: the row norms of `q φ(M)`, normalized by those of the
diagonalizing frame `q`, agree at Galois conjugate eigenvalues of an isometric automorphism. -/
theorem rowNorm_mul_rowNorm_eq_of_galois (q : GL (Fin n) E) {A : Matrix (Fin n) (Fin n) F}
    {d : Fin n → E} (hd : Function.Injective d)
    (hq : (q : Matrix (Fin n) (Fin n) E) * A.map (algebraMap F E) = diagonal d * q)
    (τ : E ≃ₐ[F] E) (hτ : ∀ z, ‖τ z‖ = ‖z‖) {i j : Fin n} (hij : τ (d i) = d j)
    (M : Matrix (Fin n) (Fin n) F) :
    rowNorm ((q : Matrix (Fin n) (Fin n) E) * M.map (algebraMap F E)) i * rowNorm q.val j =
      rowNorm ((q : Matrix (Fin n) (Fin n) E) * M.map (algebraMap F E)) j * rowNorm q.val i := by
  let τr : E →+* E := τ
  have hfix : ∀ N : Matrix (Fin n) (Fin n) F, (N.map (algebraMap F E)).map τr =
      N.map (algebraMap F E) := by
    intro N
    ext a b
    simp [τr]
  set Q' := (q : Matrix (Fin n) (Fin n) E).map τr
  have hQ : Q' * A.map (algebraMap F E) = diagonal (fun k => τ (d k)) * Q' := by
    have h := congrArg (fun N : Matrix (Fin n) (Fin n) E => N.map τr) hq
    simp only [Matrix.map_mul, hfix] at h
    rw [Matrix.diagonal_map (map_zero τr)] at h
    exact h
  have hrow := apply_eq_mul_of_mul_eq_diagonal_mul q hd hq hQ hij
  set c := (Q' * (q⁻¹ : GL (Fin n) E).val) i j
  have hrow' : ∀ k, τr (q.val i k) = c * q.val j k := fun k => hrow k
  have hW : ∀ b, (((q : Matrix (Fin n) (Fin n) E) * M.map (algebraMap F E)).map τr) i b =
      c * ((q : Matrix (Fin n) (Fin n) E) * M.map (algebraMap F E)) j b := by
    intro b
    rw [Matrix.map_mul, hfix, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.map_apply, hrow' k, mul_assoc]
  have hiso : ∀ N : Matrix (Fin n) (Fin n) E, rowNorm (N.map τr) i = rowNorm N i := by
    intro N
    simp only [rowNorm, Matrix.map_apply]
    congr 1
    funext b
    exact hτ _
  have h1 := rowNorm_eq_mul_of_apply_eq c hW
  have h2 := rowNorm_eq_mul_of_apply_eq c hrow
  rw [hiso] at h1 h2
  rw [h1, h2]
  ring

end Galois

section Interpolation

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- Values prescribed on the classes of conjugate roots of a squarefree polynomial are
interpolated by a polynomial over the base field (Chinese remainder theorem). -/
theorem exists_aeval_eq_of_minpoly {f : F[X]} (hf : Squarefree f) (hf0 : f ≠ 0)
    {d : Fin n → E} (hd : ∀ i, aeval (d i) f = 0) (c : F[X] → F) :
    ∃ Q : F[X], ∀ j, aeval (d j) Q = algebraMap F E (c (minpoly F (d j))) := by
  classical
  have hint : ∀ i, IsIntegral F (d i) := fun i =>
    (show IsAlgebraic F (d i) from ⟨f, hf0, hd i⟩).isIntegral
  let S := Finset.univ.image fun i => minpoly F (d i)
  have hcop : ∀ m ∈ S, ∃ u v : F[X], u * m + v * (f /ₘ m) = 1 := by
    intro m hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    have hirr := minpoly.irreducible (hint i)
    have hmon := minpoly.monic (hint i)
    have hdvd : minpoly F (d i) ∣ f := minpoly.dvd F (d i) (hd i)
    have hfac : minpoly F (d i) * (f /ₘ minpoly F (d i)) = f := by
      have := modByMonic_add_div f (minpoly F (d i))
      rwa [(modByMonic_eq_zero_iff_dvd hmon).mpr hdvd, zero_add] at this
    have hnd : ¬minpoly F (d i) ∣ f /ₘ minpoly F (d i) := by
      intro hd2
      have hsq : minpoly F (d i) * minpoly F (d i) ∣ f := by
        rw [← hfac]
        exact mul_dvd_mul_left _ hd2
      exact hirr.not_isUnit (hf _ hsq)
    exact hirr.coprime_iff_not_dvd.mpr hnd
  choose! u v huv using hcop
  refine ⟨∑ m ∈ S, C (c m) * (v m * (f /ₘ m)), fun j => ?_⟩
  have hjS : minpoly F (d j) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [map_sum, Finset.sum_eq_single (minpoly F (d j))]
  · have h1 := congrArg (aeval (d j)) (huv _ hjS)
    rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, zero_add, map_one] at h1
    rw [map_mul, map_mul, aeval_C, h1, mul_one]
  · intro m hm hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    have hmon := minpoly.monic (hint i)
    have hmj : aeval (d j) (minpoly F (d i)) ≠ 0 := fun h0 =>
      hne (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hint i)) h0 hmon)
    have hfac : minpoly F (d i) * (f /ₘ minpoly F (d i)) = f := by
      have := modByMonic_add_div f (minpoly F (d i))
      rwa [(modByMonic_eq_zero_iff_dvd hmon).mpr (minpoly.dvd F (d i) (hd i)), zero_add] at this
    have hq0 : aeval (d j) (f /ₘ minpoly F (d i)) = 0 := by
      have h0 := hd j
      rw [← hfac, map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hmj
    rw [map_mul, map_mul, hq0, mul_zero, mul_zero]
  · intro h
    exact absurd hjS h

end Interpolation

section Core

variable {F E : Type*} [Field F] [NormedField E] [IsUltrametricDist E] [Algebra F E]
  {n : ℕ} [Nonempty (Fin n)]

omit [IsUltrametricDist E] [Nonempty (Fin n)] in
/-- Polynomial expressions commute with extending the scalars of a matrix. -/
theorem map_aeval_eq (A : Matrix (Fin n) (Fin n) F) (Q : F[X]) :
    (aeval A Q).map (algebraMap F E) = aeval (A.map (algebraMap F E)) Q :=
  (aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId F E)) A Q).symm

/-- A uniformizer-power choice: every positive real `v` can be rescaled by an integral power
of `ρ ∈ (0, 1)` into the window `(ρ, 1]`. -/
theorem exists_zpow_mul_mem_Ioc {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {v : ℝ} (hv : 0 < v) :
    ∃ k : ℤ, ρ < ρ ^ k * v ∧ ρ ^ k * v ≤ 1 := by
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow hv (one_lt_inv_iff₀.mpr ⟨hρ0, hρ1⟩)
  rw [_root_.inv_zpow] at hm1 hm2
  have hpos : 0 < ρ ^ m := zpow_pos hρ0 m
  have hpos' : 0 < ρ ^ (m + 1) := zpow_pos hρ0 (m + 1)
  refine ⟨m + 1, ?_, ?_⟩
  · have h1 := mul_lt_mul_of_pos_left hm1 hpos
    rw [mul_inv_cancel₀ hpos.ne'] at h1
    rw [zpow_add_one₀ hρ0.ne', mul_comm (ρ ^ m) ρ, mul_assoc]
    exact lt_mul_of_one_lt_right hρ0 h1
  · have h2 := mul_le_mul_of_nonneg_left hm2 hpos'.le
    rwa [mul_inv_cancel₀ hpos'.ne'] at h2

/-- Let `q` diagonalize the regular semisimple `γ` over `E` with distinct
eigenvalues `d`. Assume that isometric automorphisms exchange conjugate eigenvalues and
that polynomial interpolation over the minimal polynomial classes is possible. Fix `π : F`
with `0 < ‖algebraMap F E π‖ < 1`. Take entry norms after mapping the entries to `E`. For every `x`,
there is an `s` in the centralizer of `γ` for which the entry norms of `sx` are bounded by
`glNorm q ^ 2`. For any invertible `G` diagonalized by `q x`, the product of each entry norm
of `(sx)⁻¹` and the norm of the off-diagonal discriminant product of `G` is bounded by
`‖algebraMap F E π‖⁻¹ * glNorm G ^ (3 * n ^ 2 + n)`. When the discriminant norm is positive,
dividing by it gives a bound on the inverse entry norms. -/
theorem exists_commute_entry_bounds (γ : GL (Fin n) F) (q : GL (Fin n) E) {d : Fin n → E}
    (hd : Function.Injective d)
    (hq : (q : Matrix (Fin n) (Fin n) E) * (γ : Matrix (Fin n) (Fin n) F).map (algebraMap F E) =
      diagonal d * q)
    (hgal : ∀ i j, minpoly F (d i) = minpoly F (d j) →
      ∃ τ : E ≃ₐ[F] E, (∀ z, ‖τ z‖ = ‖z‖) ∧ τ (d i) = d j)
    (hinterp : ∀ c : F[X] → F, ∃ Q : F[X],
      ∀ j, aeval (d j) Q = algebraMap F E (c (minpoly F (d j))))
    {π : F} (hπ0 : 0 < ‖algebraMap F E π‖) (hπ1 : ‖algebraMap F E π‖ < 1)
    (x : GL (Fin n) F) :
    ∃ s : GL (Fin n) F, Commute s γ ∧
      (∀ a b, ‖algebraMap F E (((s * x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a b)‖ ≤
        glNorm q ^ 2) ∧
      ∀ (G : GL (Fin n) E) (lam : Fin n → E),
        ((q * Matrix.GeneralLinearGroup.map (algebraMap F E) x : GL (Fin n) E) :
          Matrix (Fin n) (Fin n) E) * G =
          diagonal lam * (q * Matrix.GeneralLinearGroup.map (algebraMap F E) x : GL (Fin n) E) →
        ∀ a b, ‖algebraMap F E ((((s * x)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a b)‖ *
            ‖∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - lam p.1 / lam p.2)‖ ≤
          ‖algebraMap F E π‖⁻¹ * glNorm G ^ (3 * n ^ 2 + n) := by
  classical
  set ι := algebraMap F E with hιdef
  set φ : GL (Fin n) F →* GL (Fin n) E := Matrix.GeneralLinearGroup.map ι with hφdef
  have hφ : ∀ g : GL (Fin n) F, ((φ g : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      (g : Matrix (Fin n) (Fin n) F).map ι := fun g => rfl
  set w : GL (Fin n) E := q * φ x with hwdef
  have hw : (w : Matrix (Fin n) (Fin n) E) = q.val * (x : Matrix (Fin n) (Fin n) F).map ι := by
    rw [hwdef, Units.val_mul, hφ]
  set ρ := ‖ι π‖ with hρdef
  set r : Fin n → ℝ := fun j => rowNorm (w : Matrix (Fin n) (Fin n) E) j /
    rowNorm (q : Matrix (Fin n) (Fin n) E) j with hrdef
  have hr : ∀ j, 0 < r j := fun j => div_pos (rowNorm_pos w j) (rowNorm_pos q j)
  have hrw : ∀ j, rowNorm (w : Matrix (Fin n) (Fin n) E) j =
      r j * rowNorm (q : Matrix (Fin n) (Fin n) E) j := fun j =>
    (div_mul_cancel₀ _ (rowNorm_pos q j).ne').symm
  have hrgal : ∀ i j, minpoly F (d i) = minpoly F (d j) → r i = r j := by
    intro i j hm
    obtain ⟨τ, hτ, hij⟩ := hgal i j hm
    have h := rowNorm_mul_rowNorm_eq_of_galois q hd hq τ hτ hij (x : Matrix (Fin n) (Fin n) F)
    simp only [hrdef, hw]
    rw [div_eq_div_iff (rowNorm_pos q i).ne' (rowNorm_pos q j).ne']
    exact h
  choose! k hk1 hk2 using fun v (hv : 0 < v) => exists_zpow_mul_mem_Ioc hπ0 hπ1 hv
  have hπne : π ≠ 0 := by
    rintro rfl
    rw [hρdef, map_zero, norm_zero] at hπ0
    exact lt_irrefl 0 hπ0
  set c : F[X] → F := fun m =>
    if h : ∃ j, minpoly F (d j) = m then π ^ k (r h.choose) else 1 with hcdef
  have hc : ∀ j, c (minpoly F (d j)) = π ^ k (r j) := by
    intro j
    have hex : ∃ i, minpoly F (d i) = minpoly F (d j) := ⟨j, rfl⟩
    rw [hcdef]
    dsimp only
    rw [dite_eq_left hex, hrgal _ _ hex.choose_spec]
  obtain ⟨Q, hQ⟩ := hinterp c
  set μ : Fin n → E := fun j => ι (π ^ k (r j)) with hμdef
  have hμnorm : ∀ j, ‖μ j‖ = ρ ^ k (r j) := fun j => by
    change ‖ι (π ^ k (r j))‖ = _
    rw [map_zpow₀, norm_zpow]
  have hρ0 := hπ0
  have hμpos : ∀ j, 0 < ‖μ j‖ := fun j => by rw [hμnorm]; exact zpow_pos hρ0 _
  set s₀ : Matrix (Fin n) (Fin n) F := aeval (γ : Matrix (Fin n) (Fin n) F) Q with hs₀def
  have hs₀ : (q : Matrix (Fin n) (Fin n) E) * s₀.map ι = diagonal μ * q := by
    rw [hs₀def, map_aeval_eq, mul_aeval_eq_of_mul_eq hq Q, aeval_diagonal]
    congr 2
    funext j
    rw [hQ j, hc j]
  have hdet : s₀.det ≠ 0 := by
    have h1 := congrArg Matrix.det hs₀
    have hmapdet : (s₀.map ι).det = ι s₀.det := (RingHom.map_det ι s₀).symm
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm, hmapdet] at h1
    have hq0 : (q : Matrix (Fin n) (Fin n) E).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp q.isUnit |>.ne_zero
    have h2 : ι s₀.det = (diagonal μ).det := mul_right_cancel₀ hq0 h1
    rw [Matrix.det_diagonal] at h2
    intro h0
    rw [h0, map_zero] at h2
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => norm_pos_iff.mp (hμpos j)) h2.symm
  set s : GL (Fin n) F := Matrix.GeneralLinearGroup.mkOfDetNeZero s₀ hdet with hsdef
  have hsval : (s : Matrix (Fin n) (Fin n) F) = s₀ := rfl
  refine ⟨s, ?_, ?_, ?_⟩
  · show s * γ = γ * s
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hsval, hs₀def]
    exact (mul_aeval_eq_of_mul_eq (rfl : (γ : Matrix (Fin n) (Fin n) F) * γ = γ * γ) Q).symm
  · -- `φ (s x) = q⁻¹ (diag μ) w`
    intro a b
    have hsx : ((φ (s * x) : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
        (q⁻¹ : GL (Fin n) E).val * (diagonal μ * w.val) := by
      rw [map_mul, Units.val_mul, hφ, hφ, hsval, hw, ← mul_assoc (diagonal μ), ← hs₀,
        ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    have he : ι (((s * x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a b) =
        ((φ (s * x) : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) a b := rfl
    rw [he, hsx]
    refine (norm_mul_apply_le _ _ a b).trans ?_
    have h1 : rowNorm ((q⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) a ≤ glNorm q :=
      (rowNorm_le_entryNorm _ a).trans (le_max_right _ _)
    have h2 : HarishChandraSchwartz.entryNorm (diagonal μ * w.val) ≤ glNorm q := by
      refine HarishChandraSchwartz.entryNorm_le fun j b => ?_
      rw [Matrix.diagonal_mul, norm_mul, hμnorm]
      calc ρ ^ k (r j) * ‖w.val j b‖ ≤ ρ ^ k (r j) * (r j * rowNorm q.val j) :=
            mul_le_mul_of_nonneg_left ((norm_le_rowNorm _ j b).trans (hrw j).le)
              (zpow_pos hρ0 _).le
        _ = (ρ ^ k (r j) * r j) * rowNorm q.val j := by ring
        _ ≤ 1 * rowNorm q.val j :=
            mul_le_mul_of_nonneg_right (hk2 _ (hr j)) (rowNorm_nonneg _ j)
        _ ≤ glNorm q := by
            rw [one_mul]
            exact (rowNorm_le_entryNorm _ j).trans (le_max_left _ _)
    calc _ ≤ glNorm q * glNorm q :=
          mul_le_mul h1 h2 (HarishChandraSchwartz.entryNorm_nonneg _) (glNorm_nonneg q)
      _ = glNorm q ^ 2 := (sq _).symm
  · intro G lam hG a b
    have hμne : ∀ j, μ j ≠ 0 := fun j => norm_pos_iff.mp (hμpos j)
    have hsx : ((φ (s * x) : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
        (q⁻¹ : GL (Fin n) E).val * (diagonal μ * w.val) := by
      rw [map_mul, Units.val_mul, hφ, hφ, hsval, hw, ← mul_assoc (diagonal μ), ← hs₀,
        ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    have hinv : (((φ (s * x))⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
        (w⁻¹ : GL (Fin n) E).val * diagonal (fun j => (μ j)⁻¹) * q.val := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hsx]
      have hD : diagonal μ * diagonal (fun j => (μ j)⁻¹) = 1 := by
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext j
        exact mul_inv_cancel₀ (hμne j)
      calc (q⁻¹ : GL (Fin n) E).val * (diagonal μ * w.val) *
            ((w⁻¹ : GL (Fin n) E).val * diagonal (fun j => (μ j)⁻¹) * q.val)
          = (q⁻¹ : GL (Fin n) E).val * diagonal μ * (w.val * (w⁻¹ : GL (Fin n) E).val) *
            diagonal (fun j => (μ j)⁻¹) * q.val := by simp only [mul_assoc]
        _ = (q⁻¹ : GL (Fin n) E).val * (diagonal μ * diagonal (fun j => (μ j)⁻¹)) * q.val := by
            rw [Units.mul_inv, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hD, mul_one, Units.inv_mul]
    have he : ι ((((s * x)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a b) =
        (((φ (s * x))⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) a b := by
      rw [← map_inv]
      rfl
    rw [he, hinv, Matrix.mul_apply, ← norm_mul, Finset.sum_mul]
    have hN : 0 ≤ ρ⁻¹ * glNorm G ^ (3 * n ^ 2 + n) :=
      mul_nonneg (inv_nonneg.mpr hρ0.le) (pow_nonneg (glNorm_nonneg G) _)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hN fun j _ => ?_
    rw [Matrix.mul_diagonal, norm_mul, norm_mul, norm_mul, norm_inv, hμnorm]
    have hkey := norm_inv_mul_rowNorm_mul_disc_le w G hG a j
    have hq1 : (ρ ^ k (r j))⁻¹ * ‖q.val j b‖ ≤ ρ⁻¹ * rowNorm w.val j := by
      have hlt := hk1 _ (hr j)
      have hzpos : 0 < ρ ^ k (r j) := zpow_pos hρ0 _
      have hρne := hρ0.ne'
      have hzne := hzpos.ne'
      have h3 : (ρ ^ k (r j))⁻¹ ≤ ρ⁻¹ * r j := by
        refine le_of_mul_le_mul_left ?_ (mul_pos hρ0 hzpos)
        calc ρ * ρ ^ k (r j) * (ρ ^ k (r j))⁻¹ = ρ := by field_simp
          _ ≤ ρ ^ k (r j) * r j := hlt.le
          _ = ρ * ρ ^ k (r j) * (ρ⁻¹ * r j) := by field_simp
      calc (ρ ^ k (r j))⁻¹ * ‖q.val j b‖ ≤ (ρ ^ k (r j))⁻¹ * rowNorm q.val j :=
            mul_le_mul_of_nonneg_left (norm_le_rowNorm _ j b) (inv_nonneg.mpr hzpos.le)
        _ ≤ (ρ⁻¹ * r j) * rowNorm q.val j :=
            mul_le_mul_of_nonneg_right h3 (rowNorm_nonneg _ j)
        _ = ρ⁻¹ * rowNorm w.val j := by rw [hrw j, mul_assoc]
    calc _ = ‖(w⁻¹ : GL (Fin n) E).val a j‖ * ((ρ ^ k (r j))⁻¹ * ‖q.val j b‖) *
          ‖∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - lam p.1 / lam p.2)‖ := by ring
      _ ≤ ‖(w⁻¹ : GL (Fin n) E).val a j‖ * (ρ⁻¹ * rowNorm w.val j) *
          ‖∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - lam p.1 / lam p.2)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 (norm_nonneg _))
            (norm_nonneg _)
      _ = ρ⁻¹ * (‖(w⁻¹ : GL (Fin n) E).val a j‖ * rowNorm w.val j *
          ‖∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - lam p.1 / lam p.2)‖) := by ring
      _ ≤ ρ⁻¹ * glNorm G ^ (3 * n ^ 2 + n) :=
          mul_le_mul_of_nonneg_left hkey (inv_nonneg.mpr hρ0.le)

end Core

section Main

/-- A matrix with separable split characteristic polynomial is conjugate to a diagonal matrix
with distinct entries. -/
theorem exists_mul_eq_diagonal_mul {E : Type u} [Field E] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E) (hA : A.charpoly.Separable) (hsplit : A.charpoly.Splits) :
    ∃ (q : GL (Fin n) E) (d : Fin n → E), Function.Injective d ∧
      (q : Matrix (Fin n) (Fin n) E) * A = diagonal d * q := by
  classical
  let roots : Finset E := ⟨A.charpoly.roots, nodup_roots hA⟩
  have hcard : roots.card = n := by
    change A.charpoly.roots.card = n
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq hcard).symm
  let d : Fin n → E := fun i => (e i).val
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  have hchar : A.charpoly = (diagonal d).charpoly := by
    rw [charpoly_diagonal]
    calc
      A.charpoly = (A.charpoly.roots.map fun x => X - C x).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq
          A.charpoly_monic hsplit.natDegree_eq_card_roots.symm).symm
      _ = ∏ x ∈ roots, (X - C x) := rfl
      _ = ∏ i, (X - C (d i)) := by
        rw [← Finset.prod_coe_sort]
        exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  obtain ⟨q, hq⟩ := matrixConj_of_squarefree_charpoly_eq A (diagonal d) hA.squarefree hchar
  refine ⟨q, d, hd, ?_⟩
  rw [← hq, mul_assoc, Units.inv_mul, mul_one]

/-- A matrix commuting with a diagonal matrix with distinct entries is diagonal. -/
theorem eq_diagonal_of_commute_diagonal {E : Type*} [Field E] {n : ℕ}
    {d : Fin n → E} (hd : Function.Injective d) {A : Matrix (Fin n) (Fin n) E}
    (h : A * diagonal d = diagonal d * A) : A = diagonal A.diag := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · rw [diagonal_apply_ne _ hij]
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) h
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (d i)] at he
    have hz : A i j * (d j - d i) = 0 := by rw [mul_sub, he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hd.ne (Ne.symm hij)))

/-- The largest entry of a matrix is attained. -/
theorem exists_entryNorm_eq {E : Type*} [NormedField E] {n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin n) (Fin n) E) : ∃ a b, HarishChandraSchwartz.entryNorm A = ‖A a b‖ := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ij : Fin n × Fin n => ‖A ij.1 ij.2‖)
  exact ⟨p.1, p.2, hp⟩

/-- Conjugators of regular points of a rational maximal torus of `GL_n(F)` can be chosen,
modulo the torus, with Waldspurger height bounded linearly by the height of the conjugate and
the absolute value of the logarithm of the absolute Weyl discriminant. -/
def WeylTorusConjugatorHeightStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (T : WeylTorus F n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T.regularPoints) (x : GeneralLinear n F),
      ∃ s : T.val, matrixHeight F n ((s : GeneralLinear n F) * x) ≤
        C * (1 + matrixHeight F n (x⁻¹ * (t.val : GeneralLinear n F) * x) +
          |Real.log (T.discriminantWeight t : ℝ)|)

theorem exists_conjugator_matrixHeight_le : WeylTorusConjugatorHeightStatement.{u} := by
  classical
  intro F _ _ _ _ n T
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, le_rfl, fun t x => ⟨1, ?_⟩⟩
    rw [matrixHeight_zero_dim, zero_mul]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  obtain ⟨γ, hγ, hT⟩ := T.property
  let E := (γ : Matrix (Fin n) (Fin n) F).charpoly.SplittingField
  let : NontriviallyNormedField E := LocalField.FiniteExtension.normedField F E
  let : NormedAlgebra F E := LocalField.FiniteExtension.normedAlgebra F E
  let : IsUltrametricDist E := LocalField.FiniteExtension.ultrametric F E
  let ι := algebraMap F E
  let φ : GeneralLinear n F →* GeneralLinear n E := Matrix.GeneralLinearGroup.map ι
  let absF := LocalField.residueNormalizedAbsoluteValue F
  have hγsep : ((γ : Matrix (Fin n) (Fin n) F).map ι).charpoly.Separable := by
    rw [Matrix.charpoly_map]
    exact hγ.map
  have hγsplit : ((γ : Matrix (Fin n) (Fin n) F).map ι).charpoly.Splits := by
    rw [Matrix.charpoly_map]
    exact SplittingField.splits _
  obtain ⟨q, d, hd, hq⟩ := exists_mul_eq_diagonal_mul _ hγsep hγsplit
  have hroot : ∀ i, aeval (d i) (γ : Matrix (Fin n) (Fin n) F).charpoly = 0 := by
    intro i
    have hconj : ((γ : Matrix (Fin n) (Fin n) F).map ι).charpoly = (diagonal d).charpoly := by
      have h1 : (q : Matrix (Fin n) (Fin n) E) * (γ : Matrix (Fin n) (Fin n) F).map ι *
          (q : Matrix (Fin n) (Fin n) E)⁻¹ = diagonal d := by
        rw [hq, mul_assoc, ← Matrix.coe_units_inv, Units.mul_inv, mul_one]
      rw [← h1, Matrix.charpoly_units_conj]
    rw [aeval_def, ← eval_map, ← Matrix.charpoly_map, hconj, Matrix.charpoly_diagonal, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hinterp := fun c => exists_aeval_eq_of_minpoly (F := F) (E := E) hγ.squarefree
    (Matrix.charpoly_monic _).ne_zero hroot c
  have hgal : ∀ i j, minpoly F (d i) = minpoly F (d j) →
      ∃ τ : E ≃ₐ[F] E, (∀ z, ‖τ z‖ = ‖z‖) ∧ τ (d i) = d j := by
    intro i j hm
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := E)).mp hm.symm
    exact ⟨τ, fun z => (spectralNorm_eq_of_equiv τ z).symm, hτ⟩
  have hι : ∀ a b : F, ‖ι a‖ ≤ ‖ι b‖ → absF a ≤ absF b := by
    intro b c h
    refine LocalField.residueNormalizedAbsoluteValue_le_of_vle F
      ((Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F) b c).mpr
        ((LocalGalois.localNormedField_le F b c).mp ?_))
    simpa only [ι, norm_algebraMap'] using h
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one F
  have hπ0' : 0 < ‖ι π‖ := by simpa only [ι, norm_algebraMap'] using hπ0
  have hπ1' : ‖ι π‖ < 1 := by simpa only [ι, norm_algebraMap'] using hπ1
  obtain ⟨κ, hκ⟩ := NormedField.exists_lt_norm F (max 1 (max (glNorm q ^ 2) ‖ι π‖⁻¹))
  have hκ' : max 1 (max (glNorm q ^ 2) ‖ι π‖⁻¹) < ‖ι κ‖ := by
    simpa only [ι, norm_algebraMap'] using hκ
  have hκ1 : 1 ≤ absF κ := by
    rw [← AbsoluteValue.map_one absF]
    exact hι 1 κ (by rw [map_one, norm_one]; exact (le_max_left _ _).trans hκ'.le)
  have hκq : glNorm q ^ 2 ≤ ‖ι κ‖ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hκ'.le
  have hκπ : ‖ι π‖⁻¹ ≤ ‖ι κ‖ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hκ'.le
  set N := 3 * n ^ 2 + n with hNdef
  set C : ℝ := max (max (Real.log (absF κ)) N) 1 with hCdef
  refine ⟨C, le_max_of_le_right zero_le_one, fun t x => ?_⟩
  set tt : GeneralLinear n F := t.val.val with htt
  obtain ⟨s, hsγ, hs1, hs2⟩ := exists_commute_entry_bounds γ q hd hq hgal hinterp hπ0' hπ1' x
  have hsT : s ∈ T.val := by
    rw [← hT, glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact hsγ.eq
  refine ⟨⟨s, hsT⟩, ?_⟩
  -- Diagonalize the torus point.
  have htγ : (tt : Matrix (Fin n) (Fin n) F) * γ = γ * tt := by
    have ht : tt ∈ glCentralizer γ := by rw [hT]; exact t.val.property
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at ht
    exact congrArg Units.val ht
  set A := (q : Matrix (Fin n) (Fin n) E) * ((φ tt : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) *
    ((q⁻¹ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) with hAdef
  have hdq : diagonal d = (q : Matrix (Fin n) (Fin n) E) *
      ((φ γ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) *
      ((q⁻¹ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) := by
    change diagonal d = (q : Matrix (Fin n) (Fin n) E) * (γ : Matrix (Fin n) (Fin n) F).map ι *
      ((q⁻¹ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E)
    rw [hq, mul_assoc, Units.mul_inv, mul_one]
  have hφc : ((φ tt : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) *
      ((φ γ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) =
      ((φ γ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) *
      ((φ tt : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) := by
    change (tt : Matrix (Fin n) (Fin n) F).map ι * (γ : Matrix (Fin n) (Fin n) F).map ι =
      (γ : Matrix (Fin n) (Fin n) F).map ι * (tt : Matrix (Fin n) (Fin n) F).map ι
    rw [← Matrix.map_mul, ← Matrix.map_mul, htγ]
  have hAdiag : A = diagonal A.diag := by
    refine eq_diagonal_of_commute_diagonal hd ?_
    rw [hdq, hAdef]
    simpa only [mul_assoc, Units.inv_mul_cancel_left] using
      congrArg (fun p : Matrix (Fin n) (Fin n) E =>
        (q : Matrix (Fin n) (Fin n) E) * p * ((q⁻¹ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E))
        hφc
  have hlam : (q : Matrix (Fin n) (Fin n) E) *
      ((φ tt : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) = diagonal A.diag * q := by
    rw [← hAdiag, hAdef, mul_assoc _ ((q⁻¹ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E),
      Units.inv_mul, mul_one]
  -- The conjugate `y = x⁻¹ t x`.
  set y : GeneralLinear n F := x⁻¹ * tt * x with hydef
  have hG : ((q * φ x : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) *
      ((φ y : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) =
      diagonal A.diag * ((q * φ x : GeneralLinear n E) : Matrix (Fin n) (Fin n) E) := by
    have hgrp : q * φ x * φ y = q * φ tt * φ x := by
      simp only [hydef, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
    rw [← Units.val_mul, hgrp]
    simp only [Units.val_mul]
    rw [hlam, mul_assoc]
  -- The discriminant.
  have hlamne := (mul_inv_eq_diagonal_inv_mul q (φ tt) hlam).1
  let du : Fin n → Eˣ := fun i => Units.mk0 (A.diag i) (hlamne i)
  have hdisc : ι (weylDiscriminant tt) =
      ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 - A.diag p.1 / A.diag p.2) := by
    refine map_weylDiscriminant_eq_prod_of_conj ι tt q⁻¹ du ?_
    apply Units.ext
    rw [inv_inv, Iwasawa.diagonalUnits_val]
    simp only [Units.val_mul, du, Units.val_mk0]
    exact hAdiag
  have hD0 : weylDiscriminant tt ≠ 0 := by
    obtain ⟨hu, he⟩ := det_ordinaryWeylDifferential t.val.val t.property
    rw [← he]
    exact hu.ne_zero
  have hDpos : 0 < absF (weylDiscriminant tt) := absF.pos hD0
  have hDw : (T.discriminantWeight t : ℝ) = absF (weylDiscriminant tt) := rfl
  -- A norm-realizing entry of `y` or `y⁻¹`.
  have hσy : 0 ≤ matrixHeight F n y := Real.log_nonneg (one_le_max_entryNorm hn y)
  have hexp : Real.exp (matrixHeight F n y) = max (BaseChange.entryNorm F n y.val)
      (BaseChange.entryNorm F n (y⁻¹ : GeneralLinear n F).val) :=
    Real.exp_log (zero_lt_one.trans_le (one_le_max_entryNorm hn y))
  obtain ⟨h, hh, hhF⟩ : ∃ h : F, glNorm (φ y) ≤ ‖ι h‖ ∧
      absF h ≤ Real.exp (matrixHeight F n y) := by
    obtain ⟨a, b, hab⟩ := exists_entryNorm_eq ((φ y : GeneralLinear n E) : Matrix (Fin n) (Fin n) E)
    obtain ⟨a', b', hab'⟩ := exists_entryNorm_eq
      (((φ y)⁻¹ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E)
    rcases le_total (HarishChandraSchwartz.entryNorm
        ((φ y : GeneralLinear n E) : Matrix (Fin n) (Fin n) E))
        (HarishChandraSchwartz.entryNorm
          (((φ y)⁻¹ : GeneralLinear n E) : Matrix (Fin n) (Fin n) E)) with hle | hle
    · refine ⟨((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) a' b', ?_, ?_⟩
      · rw [glNorm, max_eq_right hle, hab', ← map_inv]
        rfl
      · rw [hexp]
        exact (BaseChange.le_entryNorm _ a' b').trans (le_max_right _ _)
    · refine ⟨(y : Matrix (Fin n) (Fin n) F) a b, ?_, ?_⟩
      · rw [glNorm, max_eq_left hle, hab]
        rfl
      · rw [hexp]
        exact (BaseChange.le_entryNorm _ a b).trans (le_max_left _ _)
  -- Entry bounds over `F`.
  set B : ℝ := absF κ * Real.exp (N * matrixHeight F n y) *
    Real.exp |Real.log (absF (weylDiscriminant tt))| with hBdef
  have hκB : absF κ ≤ B := by
    have h1 : 1 ≤ Real.exp (N * matrixHeight F n y) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hσy)
    have h2 : 1 ≤ Real.exp |Real.log (absF (weylDiscriminant tt))| := Real.one_le_exp (abs_nonneg _)
    have hκ0 : 0 ≤ absF κ := zero_le_one.trans hκ1
    calc absF κ = absF κ * 1 * 1 := by ring
      _ ≤ B := mul_le_mul (mul_le_mul_of_nonneg_left h1 hκ0) h2 zero_le_one
          (mul_nonneg hκ0 (zero_le_one.trans h1))
  have hE1 : BaseChange.entryNorm F n ((s * x : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ B := by
    refine BaseChange.entryNorm_le ((zero_le_one.trans hκ1).trans hκB) fun a b => ?_
    exact (hι _ _ ((hs1 a b).trans hκq)).trans hκB
  have hE2 : BaseChange.entryNorm F n
      (((s * x)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ B := by
    refine BaseChange.entryNorm_le ((zero_le_one.trans hκ1).trans hκB) fun a b => ?_
    have h3 := hs2 (φ y) A.diag hG a b
    rw [← hdisc] at h3
    have h4 : ‖ι (((((s * x)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) a b) *
        weylDiscriminant tt)‖ ≤ ‖ι (κ * h ^ N)‖ := by
      rw [map_mul, norm_mul, map_mul, norm_mul, map_pow, norm_pow]
      refine h3.trans (mul_le_mul hκπ (pow_le_pow_left₀ (glNorm_nonneg _) hh N)
        (pow_nonneg (glNorm_nonneg _) N) (norm_nonneg _))
    have h5 := hι _ _ h4
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_pow] at h5
    have h6 : absF h ^ N ≤ Real.exp (N * matrixHeight F n y) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) hhF N
    have h7 : (absF (weylDiscriminant tt))⁻¹ ≤
        Real.exp |Real.log (absF (weylDiscriminant tt))| := by
      rw [← Real.exp_log hDpos, ← Real.exp_neg, Real.log_exp]
      exact Real.exp_le_exp.mpr (neg_le_abs _)
    calc absF ((((s * x)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) a b)
        = absF ((((s * x)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) a b) *
          absF (weylDiscriminant tt) * (absF (weylDiscriminant tt))⁻¹ := by
          field_simp
      _ ≤ absF κ * absF h ^ N * (absF (weylDiscriminant tt))⁻¹ :=
          mul_le_mul_of_nonneg_right h5 (inv_nonneg.mpr hDpos.le)
      _ ≤ B := by
          rw [hBdef]
          refine mul_le_mul (mul_le_mul_of_nonneg_left h6 (zero_le_one.trans hκ1)) h7
            (inv_nonneg.mpr hDpos.le)
            (mul_nonneg (zero_le_one.trans hκ1) (Real.exp_pos _).le)
  -- Logarithms.
  have hlogB : Real.log B = Real.log (absF κ) + N * matrixHeight F n y +
      |Real.log (absF (weylDiscriminant tt))| := by
    rw [hBdef, Real.log_mul (mul_pos (zero_lt_one.trans_le hκ1) (Real.exp_pos _)).ne'
      (Real.exp_pos _).ne', Real.log_mul (zero_lt_one.trans_le hκ1).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
  have hσ : matrixHeight F n (s * x) ≤ Real.log B := by
    refine Real.log_le_log (zero_lt_one.trans_le (one_le_max_entryNorm hn (s * x)))
      (max_le hE1 hE2)
  rw [hDw]
  change matrixHeight F n (s * x) ≤ C * (1 + matrixHeight F n y +
    |Real.log (absF (weylDiscriminant tt))|)
  have hC1 : Real.log (absF κ) ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCN : (N : ℝ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC2 : (1 : ℝ) ≤ C := le_max_right _ _
  have hab := abs_nonneg (Real.log (absF (weylDiscriminant tt)))
  calc matrixHeight F n (s * x) ≤ Real.log (absF κ) + N * matrixHeight F n y +
        |Real.log (absF (weylDiscriminant tt))| := hlogB ▸ hσ
    _ ≤ C * 1 + C * matrixHeight F n y + C * |Real.log (absF (weylDiscriminant tt))| := by
        gcongr
        · linarith
        · nlinarith
    _ = _ := by ring

end Main

end Langlands.BaseChange.WeylTorus
