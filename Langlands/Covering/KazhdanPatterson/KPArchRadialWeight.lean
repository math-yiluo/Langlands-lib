import Langlands.Covering.KazhdanPatterson.KPArchRowExtension

/-! # A determinant formula for the weight on complex matrices -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix Finset
open scoped Kronecker ContDiff ComplexOrder

variable {k n : ℕ}
local notation:max "Mat" r:max => Matrix (Fin r) (Fin r) ℂ
local notation:max "Uni" r:max => Matrix.unitaryGroup (Fin r) ℂ

lemma prod_powerDiff (n : ℕ) (x : Fin k → ℝ) :
    (∏ i, ∏ j, powerDiff n (x i) (x j)) =
      (powerWeight n x)^2 * ((n : ℝ)^k * (∏ i, x i)^(n-1)) := by
  let H := fun i j : Fin k => if i < j then powerDiff n (x j) (x i) else 1
  have he (i j : Fin k) : powerDiff n (x i) (x j) = H i j * H j i *
      (if i = j then (n : ℝ) * (x i)^(n-1) else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simpa [H, h, h.not_gt, h.ne, powerDiff] using geom_sum₂_comm (x i) (x j) n
    · simp [H, powerDiff, geom_sum₂_self]
    · simp [H, h, h.not_gt, h.ne']
  have hp : (∏ i, ∏ j, H i j) = powerWeight n x := by
    apply prod_congr rfl
    intro i _
    unfold H
    rw [← prod_filter]
    congr 1
    ext j
    simp
  simp_rw [he, prod_mul_distrib]
  rw [prod_comm (f := fun i j => H j i), hp, ← sq]
  simp [prod_mul_distrib, prod_pow]

/-- Polynomial in a matrix whose determinant collects all ordered pairs of
power divided differences on a diagonal matrix. -/
def powerTensor (n : ℕ) (A : Mat k) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  ∑ i ∈ range n, (A ^ i) ⊗ₖ (A ^ (n - 1 - i))

theorem powerTensor_diagonal (n : ℕ) (x : Fin k → ℝ) :
    powerTensor n (diagonal (fun i => (x i : ℂ))) =
      diagonal (fun ij => (powerDiff n (x ij.1) (x ij.2) : ℂ)) := by
  ext ij ab
  simp only [powerTensor, Matrix.sum_apply, diagonal_pow, diagonal_kronecker_diagonal]
  by_cases h : ij = ab
  · subst ab
    simp [powerDiff]
  · simp [diagonal_apply_ne _ h]

lemma conj_pow (U : Uni k) (A : Mat k) (m : ℕ) :
    (U.val * A * U.valᴴ)^m = U.val * A^m * U.valᴴ := by
  exact (map_pow (Unitary.conjStarAlgAut ℂ (Mat k) U) A m).symm

lemma det_unitary_conj (U : Uni k) (A : Mat k) :
    (U.val * A * U.valᴴ).det = A.det := by
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, hu, det_one, one_mul]

theorem det_powerTensor_conj (n : ℕ) (U : Uni k) (A : Mat k) :
    (powerTensor n (U.val * A * U.valᴴ)).det = (powerTensor n A).det := by
  have hu : U.val * U.valᴴ = 1 := U.property.2
  have he : powerTensor n (U.val * A * U.valᴴ) =
      U.val ⊗ₖ U.val * powerTensor n A * U.valᴴ ⊗ₖ U.valᴴ := by
    unfold powerTensor
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [conj_pow, conj_pow, mul_kronecker_mul, mul_kronecker_mul]
  rw [he, det_mul, det_mul, mul_right_comm, ← det_mul, ← mul_kronecker_mul,
    hu, one_kronecker_one, det_one, one_mul]

theorem HasSingularSquares.det_rowGram {T : Mat k} {x : Fin k → ℝ}
    (h : HasSingularSquares T x) : (rowGram T).det = ((∏ i, x i : ℝ) : ℂ) := by
  obtain ⟨U,hU⟩ := h
  rw [hU, det_unitary_conj, det_diagonal, Complex.ofReal_prod]

theorem HasSingularSquares.det_powerTensor (n : ℕ) {T : Mat k} {x : Fin k → ℝ}
    (h : HasSingularSquares T x) : (powerTensor n (rowGram T)).det =
      ((powerWeight n x : ℂ)^2 * ((n : ℂ)^k * (rowGram T).det^(n-1))) := by
  rw [h.det_rowGram]
  obtain ⟨U,hU⟩ := h
  rw [hU, det_powerTensor_conj, powerTensor_diagonal, det_diagonal, Fintype.prod_prod_type]
  simpa using congrArg Complex.ofReal (prod_powerDiff n x)

theorem exists_pos_singularSquares {T : Mat k} (ht : IsUnit T) :
    ∃ x : Fin k → ℝ, (∀ i, 0 < x i) ∧ HasSingularSquares T x := by
  have hp : (rowGram T).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hd : (rowGram T).PosDef := by
    rw [hp.posDef_iff_mulVec_injective, mulVec_injective_iff_isUnit]
    have hu := (isUnit_transpose T).mpr ht
    exact hu.mul ((isUnit_conjTranspose _).mpr hu)
  exact ⟨orderedSpectrum hd.isHermitian, fun _ => hd.eigenvalues_pos _,
    orderedSpectrum_diagonalization hd.isHermitian⟩

def powerQuotient (n : ℕ) (T : Mat k) : ℝ :=
  ((powerTensor n (rowGram T)).det / ((n : ℂ)^k * (rowGram T).det^(n-1))).re

/-- Unnormalized radial transfer weight computed without selecting eigenvalues. -/
def radialWeight (n : ℕ) (T : Mat k) : ℝ :=
  (n : ℝ) ^ (k.choose 2) * Real.sqrt (powerQuotient n T)

theorem HasSingularSquares.powerQuotient_eq (hn : 0 < n) {T : Mat k} {x : Fin k → ℝ}
    (hx : ∀ i, 0 < x i) (h : HasSingularSquares T x) :
    powerQuotient n T = (powerWeight n x)^2 := by
  have hdet : (rowGram T).det ≠ 0 := by
    rw [h.det_rowGram]
    exact_mod_cast (prod_pos fun i _ => hx i).ne'
  have h0 : (n : ℂ)^k * (rowGram T).det^(n-1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hn.ne')) (pow_ne_zero _ hdet)
  rw [powerQuotient, h.det_powerTensor, mul_div_cancel_right₀ _ h0, ← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem HasSingularSquares.radialWeight_eq (hn : 0 < n) {T : Mat k} {x : Fin k → ℝ}
    (hx : ∀ i, 0 < x i) (h : HasSingularSquares T x) :
    radialWeight n T = triangularWeight n x := by
  rw [radialWeight, h.powerQuotient_eq hn hx, Real.sqrt_sq (powerWeight_pos hn hx).le]
  rfl

theorem radialWeight_pos (hn : 0 < n) {T : Mat k} (ht : IsUnit T) :
    0 < radialWeight n T := by
  obtain ⟨x,hx,h⟩ := exists_pos_singularSquares ht
  rw [h.radialWeight_eq hn hx, triangularWeight]
  exact mul_pos (by positivity) (powerWeight_pos hn hx)

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contDiffAt_det {A : E → Matrix ι ι ℂ}
    (ha : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) p) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) p := by
  simp only [det_apply']
  exact ContDiffAt.sum fun _ _ => contDiffAt_const.mul (contDiffAt_prod fun _ _ => ha _ _)

theorem contDiffAt_matrix_pow {A : E → Matrix ι ι ℂ}
    (ha : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) p) (m : ℕ) (i j : ι) :
    ContDiffAt ℝ ∞ (fun y => (A y ^ m) i j) p := by
  induction m generalizing i j with
  | zero => simp only [pow_zero]; exact contDiffAt_const
  | succ m ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact ContDiffAt.sum fun _ _ => (ih _ _).mul (ha _ _)

theorem contDiffAt_rowGram {T : E → Mat k}
    (ht : ∀ i j, ContDiffAt ℝ ∞ (fun y => T y i j) p) (i j : Fin k) :
    ContDiffAt ℝ ∞ (fun y => rowGram (T y) i j) p := by
  simp only [rowGram, Matrix.mul_apply, conjTranspose_apply, transpose_apply]
  exact ContDiffAt.sum fun a _ => (ht a i).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp p (ht a j))

theorem contDiffAt_powerTensor {A : E → Mat k}
    (ha : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) p)
    (n : ℕ) (i j : Fin k × Fin k) :
    ContDiffAt ℝ ∞ (fun y => powerTensor n (A y) i j) p := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  simp only [powerTensor, Matrix.sum_apply, kronecker_apply]
  exact ContDiffAt.sum fun m _ => (contDiffAt_matrix_pow ha m a c).mul
    (contDiffAt_matrix_pow ha (n-1-m) b d)

theorem contDiffAt_radialWeight (hn : 0 < n) {T : E → Mat k}
    (ht : ∀ i j, ContDiffAt ℝ ∞ (fun y => T y i j) p) (hp : IsUnit (T p)) :
    ContDiffAt ℝ ∞ (fun y => radialWeight n (T y)) p := by
  obtain ⟨x,hx,h⟩ := exists_pos_singularSquares hp
  have hdet : (rowGram (T p)).det ≠ 0 := by
    rw [h.det_rowGram]
    exact_mod_cast (prod_pos fun i _ => hx i).ne'
  have h0 : (n : ℂ)^k * (rowGram (T p)).det^(n-1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hn.ne')) (pow_ne_zero _ hdet)
  have hq : ContDiffAt ℝ ∞ (fun y => powerQuotient n (T y)) p := by
    have hg := contDiffAt_rowGram ht
    have hd : ContDiffAt ℝ ∞ (fun y => (n : ℂ)^k * (rowGram (T y)).det^(n-1)) p :=
      contDiffAt_const.mul ((contDiffAt_det hg).pow (n-1))
    simp only [powerQuotient, div_eq_mul_inv]
    exact Complex.reCLM.contDiff.contDiffAt.comp p
      ((contDiffAt_det (contDiffAt_powerTensor hg n)).mul (hd.fun_inv h0))
  apply contDiffAt_const.mul
  apply hq.sqrt
  rw [h.powerQuotient_eq hn hx]
  exact pow_ne_zero _ (powerWeight_pos hn hx).ne'

end Smooth

end Langlands.KazhdanPatterson.KPArchRadial
