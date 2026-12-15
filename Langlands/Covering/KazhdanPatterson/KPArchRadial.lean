import Langlands.Global.ArchimedeanPlaceSplitting

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ

/-- The positive central scale of a rank-two matrix. -/
def radius (g : G) : ℝ := Real.sqrt ‖g.val.det‖

theorem radius_pos (g : G) : 0 < radius g :=
  Real.sqrt_pos.2 (norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero g))

@[simp] theorem radius_one : radius (1 : G) = 1 := by simp [radius]

theorem radius_mul (g h : G) : radius (g * h) = radius g * radius h := by
  simp only [radius, Units.val_mul, Matrix.det_mul, norm_mul, Real.sqrt_mul (norm_nonneg _)]

/-- Remove the positive central scale. -/
def project : G →* G where
  toFun g :=
    { val := (radius g)⁻¹ • g.val
      inv := radius g • g.inv
      val_inv := by rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (radius_pos g).ne', g.val_inv]
      inv_val := by rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ (radius_pos g).ne', g.inv_val] }
  map_one' := Units.ext (by change (radius (1 : G))⁻¹ • (1 : M) = 1; simp)
  map_mul' g h := by
    apply Units.ext
    change (radius (g * h))⁻¹ • (g.val * h.val) = ((radius g)⁻¹ • g.val) * ((radius h)⁻¹ • h.val)
    rw [radius_mul, mul_inv, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem project_val (g : G) : (project g).val = (radius g)⁻¹ • g.val := rfl

theorem norm_det_project (g : G) : ‖(project g).val.det‖ = 1 := by
  have he : (project g).val = (↑(radius g)⁻¹ : 𝕜) • g.val := by
    rw [project_val]
    ext i j
    simp [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
  rw [he, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow]
  have hp := radius_pos g
  have hsq : radius g ^ 2 = ‖g.val.det‖ := Real.sq_sqrt (norm_nonneg _)
  rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hp), inv_pow, hsq,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero g))]

theorem project_eq_self {g : G} (h : ‖g.val.det‖ = 1) : project g = g := by
  apply Units.ext
  simp [project_val, radius, h]

@[simp] theorem project_project (g : G) : project (project g) = project g :=
  project_eq_self (norm_det_project g)

theorem contDiff_det : ContDiff ℝ ∞ (fun x : M => x.det) := by
  have h (i j : Fin 2) : ContDiff ℝ ∞ (fun x : M => x i j) :=
    (Matrix.entryLinearMap ℝ 𝕜 i j).toContinuousLinearMap.contDiff
  simp only [Matrix.det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem smooth_project : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (project (𝕜 := 𝕜)) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  intro g
  have hn := Matrix.GeneralLinearGroup.det_ne_zero g
  have hd : ContDiffAt ℝ ∞ (fun x : M => Real.sqrt ‖x.det‖) g.val :=
    (contDiff_det.contDiffAt.norm 𝕜 hn).sqrt (norm_ne_zero_iff.mpr hn)
  have he : ContDiffAt ℝ ∞ (fun x : M => (Real.sqrt ‖x.det‖)⁻¹ • x) g.val :=
    (hd.inv (radius_pos g).ne').smul contDiffAt_id
  exact he.contMDiffAt.comp g (Units.contMDiff_val g)

/-- Squared Euclidean length of the last row. -/
def row (g : G) : ℝ := ‖g.val 1 0‖ ^ 2 + ‖g.val 1 1‖ ^ 2

theorem row_pos (g : G) : 0 < row g := by
  unfold row
  by_cases h : g.val 1 0 = 0
  · have hh : g.val 1 1 ≠ 0 := by
      intro he
      exact Matrix.GeneralLinearGroup.det_ne_zero g (by simp [Matrix.det_fin_two, h, he])
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hh) _)
  exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) _) (sq_nonneg _)

/-- Logarithmic diagonal ratio with respect to the ordinary real or complex norm. -/
def height (g : G) : ℝ := Real.log (‖g.val.det‖ / row g)

theorem continuous_height : Continuous (height (𝕜 := 𝕜)) := by
  have h (i j : Fin 2) : Continuous (fun g : G => g.val i j) := by fun_prop
  have hr : Continuous (row (𝕜 := 𝕜)) := ((h 1 0).norm.pow 2).add ((h 1 1).norm.pow 2)
  exact (((contDiff_det.continuous.comp Units.isOpenEmbedding_val.continuous).norm.div hr
    (fun g => (row_pos g).ne')).log (fun g => (div_pos (norm_pos_iff.mpr
      (Matrix.GeneralLinearGroup.det_ne_zero g)) (row_pos g)).ne'))

@[simp] theorem height_project (g : G) : height (project g) = height g := by
  have hr : row (project g) = (radius g)⁻¹ ^ 2 * row g := by
    simp only [row, project_val, Matrix.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (radius_pos g)), mul_pow, mul_add]
  rw [height, height, norm_det_project, hr, inv_pow, show radius g ^ 2 = ‖g.val.det‖ from
    Real.sq_sqrt (norm_nonneg _), one_div, mul_inv, inv_inv, div_eq_mul_inv]

/-- The diagonal family shifting the height by its parameter. -/
def shift (t : ℝ) : G where
  val := Matrix.diagonal (fun i => if i = 0 then (Real.exp t : 𝕜) else 1)
  inv := Matrix.diagonal (fun i => if i = 0 then (Real.exp (-t) : 𝕜) else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    suffices (fun i : Fin 2 => (if i = 0 then (Real.exp t : 𝕜) else 1) *
        (if i = 0 then (Real.exp (-t) : 𝕜) else 1)) = fun _ => 1 by rw [this, Matrix.diagonal_one]
    funext i
    split <;> simp [← RCLike.ofReal_mul, ← Real.exp_add]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    suffices (fun i : Fin 2 => (if i = 0 then (Real.exp (-t) : 𝕜) else 1) *
        (if i = 0 then (Real.exp t : 𝕜) else 1)) = fun _ => 1 by rw [this, Matrix.diagonal_one]
    funext i
    split <;> simp [← RCLike.ofReal_mul, ← Real.exp_add]

theorem continuous_shift : Continuous (shift (𝕜 := 𝕜)) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
  apply continuous_matrix
  intro i j
  simp only [Function.comp_def, shift, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> norm_num <;> fun_prop

theorem height_shift (t : ℝ) (g : G) : height (shift t * g) = t + height g := by
  have hd : ‖(shift (𝕜 := 𝕜) t).val.det‖ = Real.exp t := by
    simp [shift, Matrix.det_diagonal, abs_of_pos (Real.exp_pos _)]
  have hr : row (shift t * g) = row g := by
    simp [row, shift, Matrix.diagonal_mul]
  rw [height, hr, Units.val_mul, Matrix.det_mul, norm_mul, hd, mul_div_assoc,
    Real.log_mul (Real.exp_pos t).ne' (div_pos (norm_pos_iff.mpr
      (Matrix.GeneralLinearGroup.det_ne_zero g)) (row_pos g)).ne', Real.log_exp, height]

theorem height_unitary (k : Matrix.unitaryGroup (Fin 2) 𝕜) : height (Unitary.toUnits k) = 0 := by
  have hd : ‖k.val.det‖ = 1 := by
    have hh := congrArg norm (Matrix.det_of_mem_unitary k.property).2
    rw [norm_mul, norm_star, norm_one] at hh
    nlinarith [norm_nonneg k.val.det]
  have hr : row (Unitary.toUnits k) = 1 := by
    have he := congrArg (fun x : M => x 1 1) (Matrix.mem_unitaryGroup_iff.mp k.property)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq] at he
    change k.val 1 0 * starRingEnd 𝕜 (k.val 1 0) + k.val 1 1 * starRingEnd 𝕜 (k.val 1 1) = 1 at he
    rw [RCLike.mul_conj, RCLike.mul_conj] at he
    apply RCLike.ofReal_injective (K := 𝕜)
    simp only [row, RCLike.ofReal_add, RCLike.ofReal_pow, RCLike.ofReal_one]
    exact he
  rw [height, hr, div_one]
  exact (congrArg Real.log hd).trans Real.log_one

end Langlands.KazhdanPatterson.KPArchRadial
