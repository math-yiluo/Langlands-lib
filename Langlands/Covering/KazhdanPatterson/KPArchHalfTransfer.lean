import Langlands.Covering.KazhdanPatterson.KPArchHalfAngle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff Manifold Matrix.Norms.Operator
open Real MeasureTheory Set
namespace Langlands.KazhdanPatterson.KPArchRadial

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜

/-- Real trace after removing the positive central scale. -/
def realTrace (g : G) : ℝ := RCLike.re ((project g).val 0 0 + (project g).val 1 1)

/-- Upper right minus lower left entry after normalizing the determinant. -/
def realSkew (g : G) : ℝ := RCLike.re ((project g).val 0 1 - (project g).val 1 0)

/-- Sum of the two singular values after removing the positive central scale. -/
def lengthParam (g : G) : ℝ := gap ((2 : ℝ)⁻¹ * distanceParam g) + 2

theorem lengthParam_pos (g : G) : 0 < lengthParam g :=
  add_pos_of_nonneg_of_pos (gap_nonneg _) (by norm_num)

theorem lengthParam_sq (g : G) : lengthParam g ^ 2 = excess (project g) + 4 := by
  rw [← gap_distanceParam, lengthParam]
  generalize distanceParam g = d
  unfold gap
  rw [show cosh d = cosh (2 * ((2 : ℝ)⁻¹ * d)) by congr 1; ring, cosh_two_mul, sinh_sq]
  ring

theorem lengthParam_polar (hI : RCLike.I = (0 : 𝕜)) (g : G) (hd : (project g).val.det = 1) :
    lengthParam g = polarLength (realTrace g) (realSkew g) := by
  have h := congrArg RCLike.re hd
  simp only [Matrix.det_fin_two, map_sub, RCLike.mul_re, RCLike.im_eq_zero hI,
    zero_mul, sub_zero, RCLike.one_re] at h
  rw [polarLength, ← Real.sqrt_sq (lengthParam_pos g).le, lengthParam_sq]
  congr 1
  simp only [realTrace, realSkew, map_add, map_sub, excess, RCLike.norm_sq_eq_def,
    RCLike.im_eq_zero hI, zero_mul, add_zero]
  linear_combination -2 * h

/-- Scalar half-angle transfer. Its real positive-determinant restriction uses the principal branch. -/
def halfTransfer (f : G → ℂ) (g : G) : ℂ :=
  (√(lengthParam g + realTrace g) / (2 * lengthParam g)) • f (radialRep (2 : ℝ)⁻¹ g)

theorem continuous_lengthParam : Continuous (lengthParam (𝕜 := 𝕜)) := by
  have hg : Continuous gap := by unfold gap; fun_prop
  exact
    (hg.comp (continuous_const.mul continuous_distanceParam)).add continuous_const

theorem continuous_realTrace : Continuous (realTrace (𝕜 := 𝕜)) := by
  have hp : Continuous (project (𝕜 := 𝕜)) := smooth_project.continuous
  have hc : Continuous (fun g : G => RCLike.re (g.val 0 0 + g.val 1 1)) := by fun_prop
  exact hc.comp hp

theorem continuous_halfTransfer {f : G → ℂ} (hf : Continuous f) : Continuous (halfTransfer f) := by
  have hl := continuous_lengthParam (𝕜 := 𝕜)
  exact ((hl.add continuous_realTrace).sqrt.div (continuous_const.mul hl)
    (fun g => (mul_pos (by norm_num) (lengthParam_pos g)).ne')).smul (hf.comp (continuous_radialRep _))

theorem hasCompactSupport_halfTransfer {f : G → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (halfTransfer f) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hasCompactSupport_radialTransfer (by decide : 0 < 2) hf).isCompact
  intro g hg
  apply subset_tsupport
  change radialTransfer 2 f g ≠ 0
  rw [radialTransfer, Nat.cast_ofNat]
  refine smul_ne_zero (inv_ne_zero (powerJac_pos (by decide : 0 < 2) _).ne') ?_
  intro h
  exact hg (by rw [halfTransfer, h, smul_zero])

theorem halfTransfer_polar (hI : RCLike.I = (0 : 𝕜)) (f : G → ℂ) (g : G)
    (hd : (project g).val.det = 1) :
    halfTransfer f g = halfProfile (profile f (2⁻¹ * log (radius g))) (realTrace g) (realSkew g) := by
  rw [halfTransfer, halfProfile, halfWeight, ← lengthParam_polar hI g hd,
    lengthParam, add_sub_cancel_right]
  rfl

theorem radius_triangle_sq (a b : 𝕜ˣ) (z : 𝕜) :
    radius (triangle (a ^ 2) (b ^ 2) z) = ‖(a : 𝕜)‖ * ‖(b : 𝕜)‖ := by
  rw [radius_triangle, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, norm_pow, norm_pow,
    ← mul_pow, Real.sqrt_sq (by positivity)]

theorem re_sq (hI : RCLike.I = (0 : 𝕜)) (z : 𝕜) : RCLike.re (z ^ 2) = ‖z‖ ^ 2 := by
  rw [RCLike.norm_sq_eq_def, sq, RCLike.mul_re, RCLike.im_eq_zero hI]
  ring

theorem det_project_triangle_sq (hI : RCLike.I = (0 : 𝕜)) (a b : 𝕜ˣ) (z : 𝕜) :
    (project (triangle (a ^ 2) (b ^ 2) z)).val.det = 1 := by
  have ha := norm_pos_iff.mpr a.ne_zero
  have hb := norm_pos_iff.mpr b.ne_zero
  apply (RCLike.realRingEquiv hI).injective
  rw [project_val, radius_triangle_sq, triangle_val, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_zero, mul_zero, sub_zero, map_mul, map_one, RCLike.realRingEquiv_apply,
    Units.val_pow_eq_pow_val, RCLike.smul_re, re_sq hI]
  field_simp

theorem realTrace_triangle_sq (hI : RCLike.I = (0 : 𝕜)) (a b : 𝕜ˣ) (z : 𝕜) :
    realTrace (triangle (a ^ 2) (b ^ 2) z) = gap (log (‖(a : 𝕜)‖ / ‖(b : 𝕜)‖)) + 2 := by
  have ha := norm_pos_iff.mpr a.ne_zero
  have hb := norm_pos_iff.mpr b.ne_zero
  rw [realTrace, project_val, radius_triangle_sq, triangle_val, gap, cosh_eq, exp_neg,
    exp_log (div_pos ha hb)]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, Units.val_pow_eq_pow_val, RCLike.smul_re, re_sq hI]
  field_simp
  ring

theorem realSkew_triangle (a b : 𝕜ˣ) (z : 𝕜) : realSkew (triangle a b z) = RCLike.re z := by
  have h := (radius_pos (triangle a b z)).ne'
  rw [radius_triangle] at h
  rw [realSkew, project_val, radius_triangle, triangle_val]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_zero, sub_zero, RCLike.smul_re, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
    zero_mul, inv_mul_cancel_left₀ h]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ν : Measure 𝕜) [ν.IsAddHaarMeasure]

theorem halfProfile_split_real (hI : RCLike.I = (0 : 𝕜)) (t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℂ) :
    (∫ z, halfProfile f t (RCLike.re z) ∂ν) = ∫ z, f (‖z‖ ^ 2 + t - 2) ∂ν := by
  have hd : Module.finrank ℝ 𝕜 = 1 :=
    (RCLike.realLinearIsometryEquiv hI).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)
  have he (z : 𝕜) : halfProfile f t (RCLike.re z) = halfProfile f t ‖z‖ := by
    have h : RCLike.re z ^ 2 = ‖z‖ ^ 2 := by
      rw [RCLike.norm_sq_eq_def, RCLike.im_eq_zero hI, sq]; ring
    simp only [halfProfile, halfWeight, polarLength, h]
  have hi := halfProfile_integral (t := t) (le_refl 0) (by positivity) f
  rw [show halfSub t 0 = 0 by simp [halfSub]] at hi
  simp only [he]
  rw [integral_fun_norm_addHaar ν (halfProfile f t),
    integral_fun_norm_addHaar ν (fun u => f (u ^ 2 + t - 2))]
  simp only [hd, Nat.sub_self, pow_zero, one_smul, hi]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem halfTransfer_triangle (hI : RCLike.I = (0 : 𝕜)) (f : G → ℂ) (a b : 𝕜ˣ) (z : 𝕜) :
    halfTransfer f (triangle (a ^ 2) (b ^ 2) z) =
      halfProfile (profile f (log (√(‖(a : 𝕜)‖ * ‖(b : 𝕜)‖))))
        (gap (log (‖(a : 𝕜)‖ / ‖(b : 𝕜)‖)) + 2) (RCLike.re z) := by
  rw [halfTransfer_polar hI _ _ (det_project_triangle_sq hI a b z), realTrace_triangle_sq hI,
    realSkew_triangle, radius_triangle_sq, Real.log_sqrt (by positivity), div_eq_inv_mul _ (2 : ℝ)]

theorem integral_triangle_halfTransfer (hI : RCLike.I = (0 : 𝕜))
    {f : G → ℂ} (hf : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g)
    (a b : 𝕜ˣ) :
    (∫ z, halfTransfer f (triangle (a ^ 2) (b ^ 2) z) ∂ν) = ∫ z, f (triangle a b z) ∂ν := by
  simp only [halfTransfer_triangle hI]
  rw [halfProfile_split_real ν hI _ (add_nonneg (gap_nonneg _) (by norm_num))]
  apply integral_congr_ae
  filter_upwards with z
  rw [eq_profile hf (triangle a b z), radius_triangle, excess_triangle, ← add_assoc,
    add_sub_cancel_right, add_comm (‖z‖ ^ 2)]

end Langlands.KazhdanPatterson.KPArchRadial
