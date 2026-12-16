import Langlands.Covering.KazhdanPatterson.KPArchSingularInversion
import Langlands.Covering.KazhdanPatterson.KPArchTriangularIntegral

/-! # Inversion and determinant normalization of the complex transfer weight -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix Finset
open scoped ContDiff ComplexConjugate
variable {k n : ℕ}
local notation:max "Mat" r:max => Matrix (Fin r) (Fin r) ℂ
local notation:max "Uni" r:max => Matrix.unitaryGroup (Fin r) ℂ

lemma powerDiff_inv_mul (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    powerDiff n a⁻¹ b⁻¹ * (a*b)^(n-1) = powerDiff n a b := by
  unfold powerDiff
  rw [sum_mul, geom_sum₂_comm a b]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n-1 := Nat.le_sub_one_of_lt (mem_range.mp hi)
  rw [inv_pow, inv_pow, mul_pow, mul_mul_mul_comm, mul_comm _ (a ^ (n-1)),
    ← pow_sub₀ a ha.ne' hi', mul_comm _ (b ^ (n-1)),
    ← pow_sub₀ b hb.ne' (Nat.sub_le _ _), Nat.sub_sub_self hi', mul_comm]

lemma prod_pairs_mul (x : Fin k → ℝ) :
    (∏ i, ∏ j ∈ Ioi i, x j * x i) = (∏ i, x i) ^ (k-1) := by
  have he (i : Fin k) : univ.erase i = Iio i ∪ Ioi i := by ext j; simp
  have hd (i : Fin k) : Disjoint (Iio i) (Ioi i) :=
    disjoint_left.mpr fun _ hj hj' => (mem_Iio.mp hj).asymm (mem_Ioi.mp hj')
  calc
    _ = ∏ i, ∏ _j ∈ univ.erase i, x i := by
      simp only [he, prod_union (hd _), prod_mul_distrib]
      congr 1
      exact prod_comm' fun i j => by simp
    _ = _ := by simp [card_erase_of_mem, prod_pow]

theorem powerWeight_inv_mul (n : ℕ) {x : Fin k → ℝ} (hx : ∀ i, 0 < x i) :
    powerWeight n x⁻¹ * (∏ i, x i)^((k-1)*(n-1)) = powerWeight n x := by
  rw [pow_mul, ← prod_pairs_mul]
  simp only [powerWeight, ← prod_pow, ← prod_mul_distrib, Pi.inv_apply,
    powerDiff_inv_mul n (hx _) (hx _)]

theorem HasSingularSquares.prod_eq {T : Mat k} {x : Fin k → ℝ}
    (h : HasSingularSquares T x) : ∏ i, x i = ‖T.det‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← h.det_rowGram, rowGram, det_mul, det_conjTranspose, det_transpose,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem HasSingularSquares.norm_det_eq {T S : Mat k} {x : Fin k → ℝ}
    (h : HasSingularSquares T x) (h' : HasSingularSquares S x) : ‖T.det‖ = ‖S.det‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.prod_eq.symm.trans h'.prod_eq)

/-- Determinant correction appropriate to normalized triangular integration. -/
def normalizedWeight (n : ℕ) (T : Mat k) : ℝ :=
  radialWeight n T / ‖T.det‖ ^ ((k-1)*(n-1))

theorem normalizedWeight_inv (hn : 0 < n) {T : Mat k} (ht : IsUnit T) :
    normalizedWeight n T⁻¹ = normalizedWeight n T := by
  obtain ⟨x,hx,h⟩ := exists_pos_singularSquares ht
  have hd : ‖T.det‖ ≠ 0 := norm_ne_zero_iff.mpr ((Matrix.isUnit_iff_isUnit_det T).mp ht).ne_zero
  have hp := powerWeight_inv_mul n hx
  rw [h.prod_eq, ← pow_mul, Nat.mul_comm 2, pow_mul, sq] at hp
  rw [normalizedWeight, normalizedWeight, (h.inv hx).radialWeight_eq hn (fun i => inv_pos.mpr (hx i)),
    h.radialWeight_eq hn hx, triangularWeight, triangularWeight, det_nonsing_inv,
    Ring.inverse_eq_inv', norm_inv, inv_pow, div_inv_eq_mul, eq_div_iff (pow_ne_zero _ hd),
    ← hp]
  simp only [mul_assoc]
  rfl

theorem HasSingularSquares.normalizedWeight_eq (hn : 0 < n) {T S : Mat k} {x : Fin k → ℝ}
    (hx : ∀ i, 0 < x i) (h : HasSingularSquares T x) (h' : HasSingularSquares S x) :
    normalizedWeight n T = normalizedWeight n S := by
  rw [normalizedWeight, normalizedWeight, h.radialWeight_eq hn hx, h'.radialWeight_eq hn hx,
    h.norm_det_eq h']

theorem normalizedWeight_mul_unitary (hn : 0 < n) {T : Mat k} (ht : IsUnit T) (L R : Uni k) :
    normalizedWeight n (L.val * T * R.val) = normalizedWeight n T := by
  obtain ⟨x,hx,h⟩ := exists_pos_singularSquares ht
  exact (h.mul_unitary L R).normalizedWeight_eq hn hx h

theorem normalizedWeight_pos (hn : 0 < n) {T : Mat k} (ht : IsUnit T) :
    0 < normalizedWeight n T := by
  have hd := norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det T).mp ht).ne_zero
  exact div_pos (radialWeight_pos hn ht) (pow_pos hd _)

theorem contDiffAt_normalizedWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    (hn : 0 < n) {T : E → Mat k} (ht : ∀ i j, ContDiffAt ℝ ∞ (fun y => T y i j) p)
    (hp : IsUnit (T p)) : ContDiffAt ℝ ∞ (fun y => normalizedWeight n (T y)) p := by
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hp).ne_zero
  exact (contDiffAt_radialWeight hn ht hp).fun_div (((contDiffAt_det ht).norm ℝ hd).pow _)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hd))

open GeneralLinear MeasureTheory

theorem det_triangularMatrix (a : Fin k → ℂ) (z : UpperEntryPair k → ℂ) :
    (triangularMatrix a z).det = ∏ i, a i := by
  have hu : (triangularMatrix a z).IsUpperTriangular := fun _ _ h => triangularMatrix_lower _ _ h
  rw [det_of_isUpperTriangular hu]
  simp

/-- Complex triangular integral with the determinant normalization of the Abel transform. -/
def abelIntegral (a : Fin k → ℂ) (F : Mat k → ℂ) : ℂ :=
  (‖∏ i, a i‖ ^ (k-1))⁻¹ • triangularIntegral a F

private theorem abel_factor (hn : 0 < n) {x : ℝ} (hd : x ≠ 0) (k : ℕ) :
    ((x^n)^(k-1))⁻¹ * x^((k-1)*(n-1)) = (x^(k-1))⁻¹ := by
  have he' : n * (k-1) = (k-1)*(n-1) + (k-1) := by
    rw [Nat.mul_comm n, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  rw [← pow_mul, he', pow_add, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hd), mul_one]

private theorem triangularIntegral_det_smul (a : Fin k → ℂ) (F : Mat k → ℂ) (d : ℕ) :
    triangularIntegral a (fun T => ‖T.det‖ ^ d • F T) =
      ‖∏ i, a i‖ ^ d • triangularIntegral a F := by
  simp only [triangularIntegral, det_triangularMatrix, integral_smul]

theorem abelIntegral_pow (hn : 0 < n) {a : Fin k → ℂ} (ha : ∀ i, a i ≠ 0)
    {F G : Mat k → ℂ} (hF : Continuous F) (hcF : HasCompactSupport F)
    (hG : Continuous G) (hcG : HasCompactSupport G)
    (hFG : ∀ T S : Mat k, ∀ x : Fin k → ℝ, StrictMono x → (∀ i, 0 < x i) →
      HasSingularSquares T x → HasSingularSquares S (x ^ n) →
      F T = normalizedWeight n T • G S) :
    abelIntegral a F = abelIntegral (a ^ n) G := by
  let d := (k-1)*(n-1)
  let H := fun T : Mat k => ‖T.det‖ ^ d • F T
  have hH : Continuous H := (continuous_id.matrix_det.norm.pow d).smul hF
  have hcH : HasCompactSupport H :=
    HasCompactSupport.smul_left (f := fun T : Mat k => ‖T.det‖ ^ d) hcF
  have he : triangularIntegral a H = triangularIntegral (a ^ n) G := by
    apply triangularIntegral_pow_of_compact hn ha hH hcH hG hcG
    intro T S x hm hx hT hS
    have hu := ((Matrix.isUnit_iff_isUnit_det T).mp (hT.isUnit hx)).ne_zero
    change ‖T.det‖ ^ d • F T = _
    rw [hFG T S x hm hx hT hS, smul_smul, normalizedWeight, hT.radialWeight_eq hn hx]
    unfold d
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))]
  have hl : triangularIntegral a H = ‖∏ i, a i‖ ^ d • triangularIntegral a F :=
    triangularIntegral_det_smul a F d
  have hd : ‖∏ i, a i‖ ≠ 0 := norm_ne_zero_iff.mpr (prod_ne_zero_iff.mpr fun i _ => ha i)
  rw [abelIntegral, abelIntegral, ← he, hl, smul_smul]
  simp only [Pi.pow_apply, prod_pow, norm_pow, d, abel_factor hn hd k]

end Langlands.KazhdanPatterson.KPArchRadial
