import Langlands.Geometry.Metric.PositiveMatrixCone
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Exponential metric increase on the positive definite matrix cone -/

noncomputable section

open Filter Matrix NormedSpace
open scoped Matrix.Norms.Frobenius Topology

namespace Langlands.Geometry.Metric.PositiveMatrix

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ
local notation "D" => MatrixPositiveLog.conjDiagonal

/-- The normalized difference, with a square root from each endpoint. -/
private def normalizedDiff (A B : PositiveMatrix n) : Mat :=
  ((root A)⁻¹).val * (B.matrix - A.matrix) * ((root B)⁻¹).val

private theorem norm_normalizedDiff_congr (g : GL n ℝ) (A B : PositiveMatrix n) :
    ‖normalizedDiff (congr g A) (congr g B)‖ = ‖normalizedDiff A B‖ := by
  let u := congrUnitary g A
  let v := congrUnitary g B
  have hu : Unitary.toUnits u * (root A)⁻¹ = (root (congr g A))⁻¹ * g := by
    change Unitary.toUnits (congrUnitary g A) * (root A)⁻¹ = _
    rw [toUnits_congrUnitary]
    group
  have hv : (root B)⁻¹ * star (Unitary.toUnits v) = star g * (root (congr g B))⁻¹ := by
    have hv' : Unitary.toUnits v * (root B)⁻¹ = (root (congr g B))⁻¹ * g := by
      change Unitary.toUnits (congrUnitary g B) * (root B)⁻¹ = _
      rw [toUnits_congrUnitary]
      group
    rw [← star_root B, ← star_inv, ← star_mul, hv', star_mul, star_inv, star_root]
  have he : (u : Mat) * normalizedDiff A B * star (v : Mat) =
      normalizedDiff (congr g A) (congr g B) := by
    change (u : Mat) * (((root A)⁻¹).val * (B.matrix - A.matrix) * ((root B)⁻¹).val) * star (v : Mat) = _
    calc
      _ = (Unitary.toUnits u * (root A)⁻¹).val * (B.matrix - A.matrix) *
          ((root B)⁻¹ * star (Unitary.toUnits v)).val := by
        simp only [Units.val_mul, Units.coe_star, Unitary.val_toUnits_apply]
        noncomm_ring
      _ = _ := by
        rw [hu, hv]
        simp only [normalizedDiff, matrix_congr, Units.val_mul, Units.coe_star]
        noncomm_ring
  rw [← he, ← Unitary.coe_star, norm_mul_unitary, norm_unitary_mul]

private theorem log_sub_sq_le_rpow_sub_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log b - Real.log a) ^ 2 ≤
      (a ^ (-(1 / 2) : ℝ) * (b - a) * b ^ (-(1 / 2) : ℝ)) ^ 2 := by
  let x := (Real.log b - Real.log a) / 2
  have hxy : Real.log b - Real.log a = 2 * x := by dsimp [x]; ring
  have he : a ^ (-(1 / 2) : ℝ) * (b - a) * b ^ (-(1 / 2) : ℝ) = 2 * Real.sinh x := by
    calc
      _ = Real.exp (Real.log a * (-(1 / 2))) *
          (Real.exp (Real.log b) - Real.exp (Real.log a)) *
          Real.exp (Real.log b * (-(1 / 2))) := by
        rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, Real.exp_log hb, Real.exp_log ha]
      _ = Real.exp x - Real.exp (-x) := by
        rw [mul_sub, sub_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1 <;> congr 1 <;> dsimp [x] <;> ring
      _ = 2 * Real.sinh x := by rw [Real.sinh_eq]; ring
  rw [hxy, he, sq_le_sq, abs_mul, abs_mul, Real.abs_sinh]
  gcongr
  exact Real.self_le_sinh_iff.mpr (abs_nonneg x)

private theorem conjDiagonal_apply (U : unitary Mat) (v : n → ℝ) :
    D U v = (U : Mat) * diagonal v * star (U : Mat) := rfl

private theorem matrix_power_diagonal (A : PositiveMatrix n) (t : ℝ) :
    (power A t).matrix = D A.posDef.isHermitian.eigenvectorUnitary
      (fun i => A.posDef.isHermitian.eigenvalues i ^ t) := by
  rw [matrix_power]
  exact MatrixPositiveLog.exp_smul_log_eq_conjDiagonal A.posDef.isStrictlyPositive t

private theorem star_mul_conjDiagonal (U : unitary Mat) (x : n → ℝ) :
    star (U : Mat) * D U x = diagonal x * star (U : Mat) := by
  rw [conjDiagonal_apply, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem U.property, one_mul]

private theorem conjDiagonal_mul (V : unitary Mat) (y : n → ℝ) :
    D V y * (V : Mat) = (V : Mat) * diagonal y := by
  rw [conjDiagonal_apply, mul_assoc, Unitary.star_mul_self_of_mem V.property, mul_one]

private theorem mixed_sub_apply (U V : unitary Mat) (x y : n → ℝ) (i j : n) :
    (star (U : Mat) * (D V y - D U x) * (V : Mat)) i j =
      (y j - x i) * (star (U : Mat) * (V : Mat)) i j := by
  rw [mul_sub, sub_mul, mul_assoc (star (U : Mat)) (D V y), conjDiagonal_mul,
    star_mul_conjDiagonal, ← mul_assoc (star (U : Mat)), mul_assoc (diagonal x)]
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

private theorem mixed_sandwich (U V : unitary Mat) (r s : n → ℝ) (M : Mat) :
    star (U : Mat) * (D U r * M * D V s) * (V : Mat) =
      diagonal r * (star (U : Mat) * M * (V : Mat)) * diagonal s := by
  calc
    _ = (star (U : Mat) * D U r) * M * (D V s * (V : Mat)) := by noncomm_ring
    _ = _ := by
      rw [star_mul_conjDiagonal, conjDiagonal_mul]
      noncomm_ring

private theorem mixed_normalizedDiff_apply (A B : PositiveMatrix n) (i j : n) :
    let hA := A.posDef.isHermitian
    let hB := B.posDef.isHermitian
    let U : unitary Mat := hA.eigenvectorUnitary
    let V : unitary Mat := hB.eigenvectorUnitary
    (star (U : Mat) * normalizedDiff A B * (V : Mat)) i j =
      (hA.eigenvalues i ^ (-(1 / 2) : ℝ) * (hB.eigenvalues j - hA.eigenvalues i) *
        hB.eigenvalues j ^ (-(1 / 2) : ℝ)) * (star (U : Mat) * (V : Mat)) i j := by
  dsimp only
  rw [normalizedDiff, root, root, ← unit_power_neg, ← unit_power_neg]
  change (star (A.posDef.isHermitian.eigenvectorUnitary : Mat) *
    ((power A (-(1 / 2))).matrix * (B.matrix - A.matrix) * (power B (-(1 / 2))).matrix) *
    (B.posDef.isHermitian.eigenvectorUnitary : Mat)) i j = _
  rw [matrix_power_diagonal, matrix_power_diagonal]
  rw [show A.matrix = D A.posDef.isHermitian.eigenvectorUnitary A.posDef.isHermitian.eigenvalues
      from MatrixPositiveLog.eq_conjDiagonal A.posDef.isHermitian,
    show B.matrix = D B.posDef.isHermitian.eigenvectorUnitary B.posDef.isHermitian.eigenvalues
      from MatrixPositiveLog.eq_conjDiagonal B.posDef.isHermitian]
  rw [mixed_sandwich, Matrix.mul_diagonal, Matrix.diagonal_mul, mixed_sub_apply]
  ring

/-- The logarithm difference is bounded in Frobenius norm by the normalized difference. -/
private theorem norm_log_sub_le_normalizedDiff (A B : PositiveMatrix n) :
    ‖B.log - A.log‖ ≤ ‖normalizedDiff A B‖ := by
  let U := A.posDef.isHermitian.eigenvectorUnitary
  let V := B.posDef.isHermitian.eigenvectorUnitary
  have hn (M : Mat) : ‖star (U : Mat) * M * (V : Mat)‖ = ‖M‖ := by
    rw [← Unitary.coe_star, norm_mul_unitary, norm_unitary_mul]
  rw [← hn (B.log - A.log), ← hn (normalizedDiff A B)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [show B.log = D V (Real.log ∘ B.posDef.isHermitian.eigenvalues) from
      MatrixPositiveLog.log_eq_conjDiagonal B.posDef.isHermitian,
    show A.log = D U (Real.log ∘ A.posDef.isHermitian.eigenvalues) from
      MatrixPositiveLog.log_eq_conjDiagonal A.posDef.isHermitian,
    mixed_sub_apply, mixed_normalizedDiff_apply]
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (log_sub_sq_le_rpow_sub_sq (A.posDef.eigenvalues_pos i) (B.posDef.eigenvalues_pos j)) (sq_nonneg _)

private theorem normalizedDiff_one_power (A : PositiveMatrix n) (t : ℝ) :
    normalizedDiff 1 (power A t) = (power A (t / 2)).matrix - (power A (-(t / 2))).matrix := by
  have hr : root (power A t) = (power A (t / 2)).unit := by
    rw [root, power_mul]
    congr 2
    ring
  rw [normalizedDiff, root_one, inv_one, Units.val_one, one_mul, matrix_one, hr,
    ← unit_power_neg, sub_mul, one_mul]
  change ((power A t).unit * (power A (-(t / 2))).unit).val - _ = _
  rw [← unit_power_add, show t + -(t / 2) = t / 2 by ring]
  rfl

private theorem norm_normalizedDiff_segment (A B : PositiveMatrix n) (s t : ℝ) :
    ‖normalizedDiff (segment A B s) (segment A B t)‖ =
      ‖normalizedDiff 1 (power (relative A B) (t - s))‖ := by
  let C := relative A B
  rw [segment, segment, norm_normalizedDiff_congr]
  rw [← norm_normalizedDiff_congr (power C (-s / 2)).unit (power C s) (power C t),
    congr_power_shift, congr_power_shift, sub_self, power_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem tendsto_normalizedDiff_one_power (A : PositiveMatrix n) :
    Tendsto (fun t : ℝ => ‖t⁻¹ • normalizedDiff 1 (power A t)‖) (𝓝[>] 0) (𝓝 ‖A.log‖) := by
  let X := (1 / 2 : ℝ) • A.log
  have h (Y : Mat) : HasDerivAt (fun t : ℝ => exp (t • Y)) Y 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const Y (0 : ℝ)
  have hX : X - (-X) = A.log := by dsimp [X]; module
  have hderiv : HasDerivAt (fun t : ℝ => exp (t • X) - exp (t • (-X))) A.log 0 := by
    rw [← hX]
    exact (h X).sub (h (-X))
  have hdiff (t : ℝ) : exp (t • X) - exp (t • (-X)) = normalizedDiff 1 (power A t) := by
    rw [normalizedDiff_one_power, matrix_power, matrix_power]
    congr 1 <;> congr 1 <;> dsimp [X] <;> module
  have ht := hderiv.tendsto_slope_zero_right.norm
  simpa only [zero_add, zero_smul, exp_zero, sub_self, sub_zero, hdiff] using ht

/-- In the Frobenius norm, the matrix logarithm does not increase affine-invariant distances. -/
theorem norm_log_sub_le_logDistance (A B : PositiveMatrix n) :
    ‖B.log - A.log‖ ≤ logDistance A B := by
  let C := relative A B
  let N (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ)
  let δ (j : ℕ) := (N j)⁻¹
  have hN (j : ℕ) : 0 < N j := by dsimp [N]; positivity
  have hδ (j : ℕ) : 0 < δ j := inv_pos.mpr (hN j)
  have hδt : Tendsto δ atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    · exact Eventually.of_forall hδ
  change ‖B.log - A.log‖ ≤ ‖C.log‖
  apply ge_of_tendsto' ((tendsto_normalizedDiff_one_power C).comp hδt)
  intro j
  let f (k : ℕ) := (segment A B ((k : ℝ) * δ j)).log
  have hstart : f 0 = A.log := by simp [f]
  have hend : f (j + 1) = B.log := by
    change (segment A B (N j * (N j)⁻¹)).log = B.log
    rw [mul_inv_cancel₀ (hN j).ne', segment_one]
  have hstep (k : ℕ) : dist (f k) (f (k + 1)) ≤ ‖normalizedDiff 1 (power C (δ j))‖ := by
    rw [dist_comm, dist_eq_norm]
    refine (norm_log_sub_le_normalizedDiff _ _).trans_eq ?_
    rw [norm_normalizedDiff_segment]
    congr 3
    push_cast
    ring
  have ht := dist_le_range_sum_of_dist_le (f := f) (j + 1) (fun {k} _ => hstep k)
  rw [hstart, hend, dist_comm, dist_eq_norm] at ht
  simpa only [Function.comp_apply, norm_smul, Real.norm_eq_abs, δ, inv_inv, Nat.abs_cast,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, N] using ht

end Langlands.Geometry.Metric.PositiveMatrix
