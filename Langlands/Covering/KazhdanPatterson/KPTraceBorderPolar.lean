import Langlands.Covering.KazhdanPatterson.KPTraceBorderCauchy

/-! # The polar factor after adjoining one real row -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Finset Matrix

variable {k : ℕ}
local notation:max "M" n:max => Matrix (Fin n) (Fin n) ℝ

/-- Adjoin a first row and a first column below which the entries are zero. -/
def realExtendRow (t : ℝ) (v : Fin k → ℝ) (T : M k) : M (k+1) :=
  Matrix.of (Fin.cons (Fin.cons t v) (fun i => Fin.cons 0 (T i)))

@[simp] theorem realExtendRow_zero_zero (t : ℝ) (v : Fin k → ℝ) (T : M k) :
    realExtendRow t v T 0 0 = t := by simp [realExtendRow]

@[simp] theorem realExtendRow_zero_succ (t : ℝ) (v : Fin k → ℝ) (T : M k) (j : Fin k) :
    realExtendRow t v T 0 j.succ = v j := by simp [realExtendRow]

@[simp] theorem realExtendRow_succ_zero (t : ℝ) (v : Fin k → ℝ) (T : M k) (i : Fin k) :
    realExtendRow t v T i.succ 0 = 0 := by simp [realExtendRow]

@[simp] theorem realExtendRow_succ_succ (t : ℝ) (v : Fin k → ℝ) (T : M k) (i j : Fin k) :
    realExtendRow t v T i.succ j.succ = T i j := by simp [realExtendRow]

theorem columnDomain_disjoint {x y : Fin k → ℝ} {P : ℝ} (hy : y ∈ columnDomain x P)
    (i j) : withProduct P y j ≠ x i := by
  intro he
  have hn : (∏ l, (x i - withProduct P y l)) ≠ 0 := by
    rw [Fin.prod_univ_succ]
    simp only [withProduct_succ]
    exact right_ne_zero_of_mul (ne_of_gt (hy.2.2 i))
  exact hn (prod_eq_zero (mem_univ j) (by rw [he, sub_self]))

private theorem det_scaled_borderCauchy (x v : Fin k → ℝ) (u b w : Fin (k+1) → ℝ)
    (A : M (k+1)) (h₀ : ∀ j, A 0 j = b j * w j)
    (h₁ : ∀ i j, A i.succ j = v i * (u j - x i)⁻¹ * w j) :
    A.det = (∏ j, w j) * ((∏ i, v i) * (borderCauchy x u b).det) := by
  let r : Fin (k+1) → ℝ := Fin.cons 1 v
  have hr : ∏ i, r i = ∏ i, v i := by simp [r, Fin.prod_univ_succ]
  rw [← hr, ← det_mul_column, ← det_mul_row]
  congr 1
  ext i j
  cases i using Fin.cases <;> simp [h₀, h₁, r, mul_comm]

section
variable {x v : Fin k → ℝ} {u : Fin (k+1) → ℝ} {t : ℝ} {L R : M (k+1)}
  (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) (hu : ∀ j, 0 < u j)
  (hne : ∀ i j, u j ≠ x i) (ht : ∏ j, u j = t * ∏ i, x i)
  (hR : realExtendRow t v (diagonal x) * R = L * diagonal u)
  (hL : (realExtendRow t v (diagonal x))ᵀ * L = R * diagonal u)

include hL hu in
private theorem border_right_zero (j : Fin (k+1)) : R 0 j = (t / u j) * L 0 j := by
  have he := congrArg (fun A : M (k+1) => A 0 j) hL
  simp [Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply] at he
  have := hu j
  field_simp
  linear_combination -he

include hL hR in
private theorem border_entries (i : Fin k) (j : Fin (k+1)) :
    x i * R i.succ j = L i.succ j * u j ∧
    v i * L 0 j + x i * L i.succ j = R i.succ j * u j := by
  have hr := congrArg (fun A : M (k+1) => A i.succ j) hR
  have hl := congrArg (fun A : M (k+1) => A i.succ j) hL
  constructor
  · simpa [Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply] using hr
  · simpa [Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply] using hl

include hL hR hx0 hu hne in
private theorem det_border_left :
    L.det = (∏ j, L 0 j) * (((∏ i, x i) * ∏ i, v i) *
      (borderCauchy (x ^ 2) (u ^ 2) 1).det) := by
  rw [← prod_mul_distrib]
  apply det_scaled_borderCauchy
  · simp
  intro i j
  obtain ⟨h₁, h₂⟩ := border_entries hR hL i j
  have hd : u j ^ 2 - x i ^ 2 ≠ 0 :=
    sub_ne_zero.mpr fun h => hne i j ((sq_eq_sq₀ (hu j).le (hx0 i).le).mp h)
  simp only [Pi.pow_apply]
  field_simp
  linear_combination -u j * h₁ - x i * h₂

include hL hR hu hne in
private theorem det_border_add :
    (L + R).det = (∏ j, L 0 j) * ((∏ i, v i) *
      (borderCauchy x u (fun j => 1 + t / u j)).det) := by
  apply det_scaled_borderCauchy
  · intro j
    rw [Matrix.add_apply, border_right_zero hu hL, add_mul, one_mul]
  intro i j
  obtain ⟨h₁, h₂⟩ := border_entries hR hL i j
  have hd : u j - x i ≠ 0 := sub_ne_zero.mpr (hne i j)
  rw [Matrix.add_apply]
  field_simp
  linear_combination -h₁ - h₂

include hx hx0 hu hne ht hR hL in
/-- For left and right singular frames of the bordered diagonal, the
normalized determinant of one plus the polar factor is the square of
the compensating real column weight. -/
theorem det_one_add_border_polar (hl : Lᵀ * L = 1) :
    (1 + L * Rᵀ).det = 2 ^ (k+1) * realColumnWeight x u ^ 2 := by
  have hs := borderCauchy_det_sq hx hx0 hu hne
  have hp := powerWeight_pos (n := 2) (by decide) hx0
  have hq := powerWeight_pos (n := 2) (by decide) hu
  have hprod : 0 < ∏ i, x i := prod_pos fun _ _ => hx0 _
  have hcross : 0 < ∏ i, ∏ j, (x i + u j) :=
    prod_pos fun _ _ => prod_pos fun _ _ => add_pos (hx0 _) (hu _)
  have hl' : L.det ≠ 0 := by
    have he := congrArg Matrix.det hl
    rw [det_mul, det_transpose, det_one] at he
    exact left_ne_zero_of_mul (he ▸ one_ne_zero)
  have he : (1 + L * Rᵀ)ᵀ * L = L + R := by
    rw [transpose_add, transpose_one, transpose_mul, transpose_transpose, add_mul, one_mul,
      Matrix.mul_assoc, hl, Matrix.mul_one]
  apply mul_right_cancel₀ hl'
  rw [← det_transpose (1 + L * Rᵀ), ← det_mul, he, det_border_add hu hne hR hL,
    borderCauchy_det_add_div hx hx0 hu hne ht, det_border_left hx0 hu hne hR hL,
    realColumnWeight, Real.sq_sqrt (by positivity), pow_succ]
  field_simp
  linear_combination (∏ j, L 0 j) * (∏ i, v i) * hs

end
end Langlands.KazhdanPatterson.KPArchRadial
