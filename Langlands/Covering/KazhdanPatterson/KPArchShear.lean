import Langlands.Covering.KazhdanPatterson.KPArchRadial
import Langlands.Group.GL.Transvection

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ

local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜

/-- The upper unipotent one-parameter subgroup. -/
def shear (x : 𝕜) : G := Langlands.GeneralLinear.transvectionUnit 0 1 (by decide) x

theorem shear_val (x : 𝕜) : (shear x).val = Matrix.transvection 0 1 x := rfl

@[simp] theorem shear_zero : shear (0 : 𝕜) = 1 := Units.ext (by simp [shear_val])

theorem shear_add (x y : 𝕜) : shear (x + y) = shear x * shear y := by
  apply Units.ext
  simp only [Units.val_mul, shear_val, Matrix.transvection_mul_transvection_same _ _
    (by decide : (0 : Fin 2) ≠ 1)]

@[simp] theorem shear_entry (x : 𝕜) : (shear x).val 0 1 = x := by
  simp [shear_val, Matrix.transvection]

theorem continuous_shear : Continuous (shear (𝕜 := 𝕜)) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
  apply continuous_matrix
  intro i j
  simp only [Function.comp_def, shear_val, Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split <;> fun_prop

@[simp] theorem shear_det (x : 𝕜) : (shear x).val.det = 1 := by
  simp [shear_val, Matrix.det_fin_two, Matrix.transvection]

@[simp] theorem project_shear (x : 𝕜) : project (shear x) = shear x := project_eq_self (by simp)

theorem height_shear (x : 𝕜) (g : G) : height (shear x * g) = height g := by
  rw [height, Units.val_mul, Matrix.det_mul, shear_det, one_mul]
  simp [height, row, shear_val]

private theorem gram_row (g : G) :
    (g.val * star g.val) 1 1 = (row g : 𝕜) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, row,
    RCLike.ofReal_add, RCLike.ofReal_pow]
  exact congrArg₂ (· + ·) (RCLike.mul_conj _) (RCLike.mul_conj _)

@[simp] theorem norm_det_unitary (k : U) : ‖(Unitary.toUnits k).val.det‖ = 1 := by
  have hh := congrArg norm (Matrix.det_of_mem_unitary k.property).2
  rw [norm_mul, norm_star, norm_one] at hh
  change ‖k.val.det‖ = 1
  nlinarith [norm_nonneg k.val.det]

@[simp] theorem project_unitary (k : U) : project (Unitary.toUnits k) = Unitary.toUnits k :=
  project_eq_self (norm_det_unitary k)

@[simp] theorem height_mul_unitary (g : G) (k : U) :
    height (g * Unitary.toUnits k) = height g := by
  have hk : (Unitary.toUnits k).val * star (Unitary.toUnits k).val = 1 :=
    Matrix.mem_unitaryGroup_iff.mp k.property
  have hr : row (g * Unitary.toUnits k) = row g := by
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [← gram_row, ← gram_row, Units.val_mul, star_mul, mul_assoc, ← mul_assoc _ _ (star g.val),
      hk, one_mul]
  rw [height, hr, Units.val_mul, Matrix.det_mul, norm_mul, norm_det_unitary, mul_one, height]

private theorem unitary_of_orthogonal (g : G) (hd : ‖g.val.det‖ = 1) (hr : row g = 1)
    (ho : (g.val * star g.val) 0 1 = 0) : g.val ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
  let B := g.val * star g.val
  have h11 : B 1 1 = 1 := by unfold B; rw [gram_row, hr, RCLike.ofReal_one]
  have h01 : B 0 1 = 0 := ho
  have h10 : B 1 0 = 0 := by
    conv_lhs => rw [show B = star B by simp [B], Matrix.star_apply]
    rw [h01, star_zero]
  have hdet : B.det = 1 := by
    unfold B
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    change g.val.det * starRingEnd 𝕜 g.val.det = 1
    rw [RCLike.mul_conj, hd, RCLike.ofReal_one, one_pow]
  rw [Matrix.det_fin_two, h11, h01, mul_one, zero_mul, sub_zero] at hdet
  apply Matrix.mem_unitaryGroup_iff.mpr
  change B = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hdet, h11, h01, h10]

/-- At height zero and determinant norm one, subtracting the orthogonal projection
of the first row onto the last produces a unitary matrix. -/
theorem shear_unitary_of_height_zero (g : G) (hd : ‖g.val.det‖ = 1) (h : height g = 0) :
    ∃ (x : 𝕜) (k : U), g = shear x * Unitary.toUnits k := by
  have hr : row g = 1 := by
    rw [height, hd] at h
    have he := Real.exp_log (div_pos one_pos (row_pos g))
    rw [h, Real.exp_zero] at he
    exact ((div_eq_iff (row_pos g).ne').mp he.symm |>.trans (one_mul _)).symm
  let x := (g.val * star g.val) 0 1
  let a := shear (-x) * g
  have ha : a.val ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
    apply unitary_of_orthogonal
    · simp [a, Matrix.det_mul, hd]
    · simpa [a, row, shear_val] using hr
    · have h11 : g.val 1 0 * star (g.val 1 0) + g.val 1 1 * star (g.val 1 1) = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hr] using gram_row g
      change ((shear (-x) * g).val * star (shear (-x) * g).val) 0 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [shear_val]
      calc
        _ = x - x * (g.val 1 0 * star (g.val 1 0) + g.val 1 1 * star (g.val 1 1)) := by
          unfold x
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, starRingEnd_apply]
          ring
        _ = 0 := by rw [h11, mul_one, sub_self]
  refine ⟨x, ⟨a.val, ha⟩, ?_⟩
  have he : Unitary.toUnits (⟨a.val, ha⟩ : U) = a := Units.ext rfl
  rw [he, show a = shear (-x) * g from rfl, ← mul_assoc, ← shear_add, add_neg_cancel,
    shear_zero, one_mul]

@[simp] theorem shift_zero : shift (𝕜 := 𝕜) 0 = 1 := by
  apply Units.ext
  simp [shift]

theorem shift_neg (t : ℝ) : shift (𝕜 := 𝕜) (-t) = (shift t)⁻¹ := Units.ext rfl

theorem shift_shear (t : ℝ) (x : 𝕜) :
    shift t * shear x = shear ((Real.exp t : 𝕜) * x) * shift t := by
  apply Units.ext
  ext i j
  simp only [Units.val_mul, shift, shear_val, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

/-- The determinant-normalized matrix is on the upper-unipotent and right-unitary
orbit of the normalized diagonal indexed by its height. -/
theorem project_decomposition (g : G) :
    ∃ (x : 𝕜) (k : U), project g = shear x * project (shift (height g)) * Unitary.toUnits k := by
  let t := height g
  obtain ⟨x, k, hk⟩ := shear_unitary_of_height_zero (project (shift (-t) * g))
    (norm_det_project _) (by rw [height_project, height_shift, neg_add_cancel])
  refine ⟨(Real.exp t : 𝕜) * x, k, ?_⟩
  calc
    project g = project (shift t) * project (shift (-t) * g) := by
      rw [← map_mul, shift_neg, mul_inv_cancel_left]
    _ = _ := by
      rw [hk, ← mul_assoc, ← project_shear x, ← map_mul, shift_shear, map_mul, project_shear]

end Langlands.KazhdanPatterson.KPArchRadial
