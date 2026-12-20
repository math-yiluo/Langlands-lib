import Langlands.Covering.KazhdanPatterson.KPTraceRealColumn

/-! # Bordered Cauchy determinants and squaring the nodes -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson.KPArchRadial
open Finset Matrix
variable {k : ℕ}

/-- The first row is free and the remaining rows are Cauchy kernels. -/
def borderCauchy (x : Fin k → ℝ) (u b : Fin (k+1) → ℝ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  .of (Fin.cons b (fun i j => (u j - x i)⁻¹))

@[simp] theorem borderCauchy_zero (x : Fin k → ℝ) (u b : Fin (k+1) → ℝ) (j) :
    borderCauchy x u b 0 j = b j := by simp [borderCauchy]

@[simp] theorem borderCauchy_succ (x : Fin k → ℝ) (u b : Fin (k+1) → ℝ) (i j) :
    borderCauchy x u b i.succ j = (u j - x i)⁻¹ := by simp [borderCauchy]

private def borderSign (k : ℕ) : ℝ :=
  (-1) ^ k * ∏ i : Fin k, ∏ _j ∈ Ioi i, (-1 : ℝ)

private theorem prod_nodeFactor (x : Fin k → ℝ) :
    ∏ i, nodeFactor x i = (∏ i : Fin k, ∏ _j ∈ Ioi i, (-1 : ℝ)) *
        (vandermonde x).det ^ 2 := by
  have he (i : Fin k) : univ.erase i = Iio i ∪ Ioi i := by ext; simp
  have hd (i : Fin k) : Disjoint (Iio i) (Ioi i) :=
    disjoint_left.mpr fun _ hj hj' => (mem_Iio.mp hj).asymm (mem_Ioi.mp hj')
  have hu : ∏ i, ∏ j ∈ Iio i, (x i - x j) = (vandermonde x).det := by
    rw [det_vandermonde]
    exact prod_comm' (fun i j => by simp)
  have hl : ∏ i, ∏ j ∈ Ioi i, (x i - x j) =
      (∏ i : Fin k, ∏ _j ∈ Ioi i, (-1 : ℝ)) * (vandermonde x).det := by
    rw [det_vandermonde, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  simp only [nodeFactor, he, prod_union (hd _), prod_mul_distrib, hu, hl]
  ring

private def borderPoly (x : Fin k → ℝ) (d : ℕ) : Fin (k+1) → Polynomial ℝ :=
  Fin.cons (Lagrange.nodal univ x)
    (fun i => Polynomial.X ^ d * Lagrange.nodal (univ.erase i) x)

private def borderEval (x : Fin k → ℝ) (u : Fin (k+1) → ℝ) (d : ℕ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  .of fun i j => (borderPoly x d i).eval (u j)

private theorem borderEval_zero (x : Fin k → ℝ) (u : Fin (k+1) → ℝ) (d : ℕ) (j) :
    borderEval x u d 0 j = ∏ i, (u j - x i) := by
  simp [borderEval, borderPoly, Lagrange.eval_nodal]

private theorem borderEval_succ (x : Fin k → ℝ) (u : Fin (k+1) → ℝ) (d : ℕ) (i j) :
    borderEval x u d i.succ j = u j ^ d * ∏ l ∈ univ.erase i, (u j - x l) := by
  simp [borderEval, borderPoly, Lagrange.eval_nodal]

private theorem borderEval_factor (x : Fin k → ℝ) (d : ℕ) (hd : d ≤ 1) :
    ∃ c : ℝ, ∀ u, (borderEval x u d).det = (vandermonde u).det * c := by
  let C := Matrix.of fun i j : Fin (k+1) => (borderPoly x d j).coeff i
  refine ⟨C.det, fun u => ?_⟩
  have hdeg (j : Fin (k+1)) : (borderPoly x d j).natDegree < k+1 := by
    cases j using Fin.cases with
    | zero => simp [borderPoly, Lagrange.natDegree_nodal]
    | succ i =>
      simp only [borderPoly, Fin.cons_succ]
      apply lt_of_le_of_lt Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_X_pow, Lagrange.natDegree_nodal, card_erase_of_mem (mem_univ i),
        card_univ, Fintype.card_fin]
      have := Fin.pos i
      omega
  have he : (borderEval x u d)ᵀ = vandermonde u * C := by
    ext i j
    rw [transpose_apply, borderEval, of_apply, Polynomial.eval_eq_sum_range' (hdeg j),
      ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
    exact sum_congr rfl fun l _ => mul_comm _ _
  rw [← det_transpose, he, det_mul]

private theorem borderEval_nodes (x : Fin k → ℝ) (d : ℕ) :
    (borderEval x (Fin.cons (0 : ℝ) x) d).det =
      ((-1)^k * ∏ i, x i) * ((∏ i, x i)^d * ∏ i, nodeFactor x i) := by
  let u : Fin (k+1) → ℝ := Fin.cons (0 : ℝ) x
  have he : (borderEval x u d).submatrix Fin.succ Fin.succ =
      diagonal (fun i => x i ^ d * nodeFactor x i) := by
    ext i j
    rw [submatrix_apply, borderEval_succ]
    simp only [u, Fin.cons_succ]
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
      rfl
    · rw [diagonal_apply_ne _ hij, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
        (sub_self _), mul_zero]
  change (borderEval x u d).det = _
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hz (i : Fin k) : borderEval x u d 0 i.succ = 0 := by
    rw [borderEval_zero]
    exact prod_eq_zero (mem_univ i) (by simp [u])
  simp only [hz, mul_zero, zero_mul, sum_const_zero,
    add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, he, det_diagonal,
    prod_mul_distrib, prod_pow]
  simp [borderEval_zero, u, prod_neg]

private theorem borderEval_det {x : Fin k → ℝ} (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (u : Fin (k+1) → ℝ) {d : ℕ} (hd : d ≤ 1) :
    (borderEval x u d).det =
      (∏ i, x i)^d * (borderSign k * (vandermonde x).det * (vandermonde u).det) := by
  obtain ⟨c, hc⟩ := borderEval_factor x d hd
  have hv : (vandermonde (Fin.cons (0 : ℝ) x)).det =
      (∏ i, x i) * (vandermonde x).det := by
    rw [det_vandermonde, det_vandermonde, Fin.prod_univ_succ]
    simp only [Fin.Ioi_zero_eq_map, prod_map, Fin.coe_succEmb, Fin.prod_Ioi_succ,
      Fin.cons_succ, Fin.cons_zero, sub_zero]
  have h := hc (Fin.cons (0 : ℝ) x)
  rw [borderEval_nodes, prod_nodeFactor, hv] at h
  have he : c = (∏ i, x i)^d * (borderSign k * (vandermonde x).det) := by
    apply mul_left_cancel₀ (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hx0 i)
      (det_vandermonde_ne_zero_iff.mpr hx))
    rw [← h, borderSign]
    ring
  rw [hc, he]
  ring

private theorem borderCauchy_det_aux {x : Fin k → ℝ} {u : Fin (k+1) → ℝ}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hu : ∀ j, u j ≠ 0) (hne : ∀ i j, u j ≠ x i) {d : ℕ} (hd : d ≤ 1) :
    ((∏ j, u j)^d * ∏ j, ∏ i, (u j - x i)) *
      (borderCauchy x u (fun j => (u j ^ d)⁻¹)).det =
        (∏ i, x i)^d * (borderSign k * (vandermonde x).det * (vandermonde u).det) := by
  rw [← borderEval_det hx hx0 u hd, ← prod_pow, ← prod_mul_distrib, ← det_mul_row]
  congr 1
  ext i j
  rw [of_apply]
  cases i using Fin.cases with
  | zero =>
    rw [borderCauchy_zero, borderEval_zero]
    have := hu j
    field_simp
  | succ i =>
    rw [borderCauchy_succ, borderEval_succ, ← mul_prod_erase _ _ (mem_univ i)]
    have := sub_ne_zero.mpr (hne i j)
    field_simp

section
variable {x : Fin k → ℝ} {u : Fin (k+1) → ℝ}
  (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i)
  (hu : ∀ j, 0 < u j) (hne : ∀ i j, u j ≠ x i)
include hx hx0 hu hne

private theorem borderCauchy_det_one :
    (∏ j, ∏ i, (u j - x i)) * (borderCauchy x u 1).det =
        borderSign k * (vandermonde x).det * (vandermonde u).det := by
  simpa only [pow_zero, inv_one, one_mul, Pi.one_def] using
    borderCauchy_det_aux hx (fun i => (hx0 i).ne') (fun j => (hu j).ne') hne (Nat.zero_le 1)

/-- Squaring both lists of nodes changes a Cauchy determinant with first
row one by the ratio of within-list and cross-list products of sums. -/
theorem borderCauchy_det_sq :
    powerWeight 2 x * powerWeight 2 u * (borderCauchy x u 1).det =
      (∏ i, ∏ j, (x i + u j)) * (borderCauchy (x ^ 2) (u ^ 2) 1).det := by
  have hne' (i j) : (u ^ 2) j ≠ (x ^ 2) i :=
    fun h => hne i j ((sq_eq_sq₀ (hu j).le (hx0 i).le).mp h)
  have hd := borderCauchy_det_one (u := u ^ 2) (injective_pow_pos (n := 2) (by decide) hx hx0)
    (fun i => sq_pos_of_pos (hx0 i)) (fun j => sq_pos_of_pos (hu j)) hne'
  have he : (∏ j, ∏ i, ((u ^ 2) j - (x ^ 2) i)) =
      (∏ i, ∏ j, (x i + u j)) * ∏ j, ∏ i, (u j - x i) := by
    simp only [Pi.pow_apply, ← powerDiff_mul, powerDiff_two, prod_mul_distrib]
    rw [prod_comm (f := fun i j => x i + u j)]
    simp only [add_comm]
  rw [he, det_vandermonde_pow, det_vandermonde_pow] at hd
  have hd0 : (∏ j, ∏ i, (u j - x i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hne i j)
  apply mul_left_cancel₀ hd0
  rw [← mul_assoc, mul_comm _ (powerWeight 2 x * powerWeight 2 u), mul_assoc,
    borderCauchy_det_one hx hx0 hu hne, ← mul_assoc (∏ j, ∏ i, (u j - x i)),
    mul_comm (∏ j, ∏ i, (u j - x i)), hd]
  ring

/-- When the product of the new nodes is the old product times `t`,
adding the reciprocal row scaled by `t` doubles the determinant. -/
theorem borderCauchy_det_add_div {t : ℝ} (ht : ∏ j, u j = t * ∏ i, x i) :
    (borderCauchy x u (fun j => 1 + t / u j)).det = 2 * (borderCauchy x u 1).det := by
  have h := borderCauchy_det_aux hx (fun i => (hx0 i).ne') (fun j => (hu j).ne') hne le_rfl
  simp only [pow_one, ht, ← borderCauchy_det_one hx hx0 hu hne] at h
  have hd0 : ((∏ i, x i) * (∏ j, ∏ i, (u j - x i))) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => (hx0 i).ne')
      (prod_ne_zero_iff.mpr fun j _ => prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hne i j))
  have ht' : t * (borderCauchy x u (fun j => (u j)⁻¹)).det = (borderCauchy x u 1).det := by
    apply mul_left_cancel₀ hd0
    linear_combination h
  let A := borderCauchy x u 1
  have he (b : Fin (k+1) → ℝ) : A.updateRow 0 b = borderCauchy x u b := by
    ext i j
    cases i using Fin.cases <;> simp [A]
  have hf : (fun j => 1 + t / u j) = (1 : Fin (k+1) → ℝ) + t • (fun j => (u j)⁻¹) := by
    ext
    simp [div_eq_mul_inv]
  rw [hf, ← he, det_updateRow_add, det_updateRow_smul, he, he, ht', two_mul]

end
end Langlands.KazhdanPatterson.KPArchRadial
