import Langlands.Covering.KazhdanPatterson.KPArchPowerDensity

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ

local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜

open Real Set

/-- Multiplication by a positive scalar in logarithmic coordinates. -/
def dilate (s : ℝ) (g : G) : G where
  val := exp s • g.val
  inv := (exp s)⁻¹ • g.inv
  val_inv := by rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ (exp_pos s).ne', g.val_inv]
  inv_val := by rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (exp_pos s).ne', g.inv_val]

theorem continuous_dilate : Continuous (fun x : ℝ × G => dilate x.1 x.2) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
  exact (Real.continuous_exp.comp continuous_fst).smul (Units.continuous_val.comp continuous_snd)

theorem radius_dilate (s : ℝ) (g : G) : radius (dilate s g) = exp s * radius g := by
  have h : (dilate s g).val = (exp s : 𝕜) • g.val := by
    ext i j
    simp [dilate, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
  rw [radius, h, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, RCLike.norm_ofReal,
    abs_of_pos (exp_pos _), Real.sqrt_mul (by positivity), Real.sqrt_sq (exp_pos _).le, radius]

@[simp] theorem project_dilate (s : ℝ) (g : G) : project (dilate s g) = project g := by
  apply Units.ext
  rw [project_val, radius_dilate, mul_inv, mul_comm, mul_smul, project_val]
  exact congrArg ((radius g)⁻¹ • ·) (inv_smul_smul₀ (exp_pos s).ne' g.val)

theorem dilate_project (g : G) : dilate (log (radius g)) (project g) = g := by
  apply Units.ext
  change exp (log (radius g)) • (project g).val = g.val
  rw [exp_log (radius_pos g), project_val, smul_inv_smul₀ (radius_pos g).ne']

theorem continuous_radius : Continuous (radius (𝕜 := 𝕜)) :=
  (contDiff_det.continuous.comp Units.continuous_val).norm.sqrt

/-- Nonnegative logarithmic ratio of singular values. -/
def distanceParam (g : G) : ℝ := gapInv (excess (project g))

theorem distanceParam_nonneg (g : G) : 0 ≤ distanceParam g :=
  gapInv_nonneg (excess_nonneg _ (norm_det_project g))

theorem continuous_distanceParam : Continuous (distanceParam (𝕜 := 𝕜)) :=
  continuousOn_gapInv.comp_continuous (continuous_excess.comp smooth_project.continuous)
    (fun g => excess_nonneg _ (norm_det_project g))

@[simp] theorem gap_distanceParam (g : G) : gap (distanceParam g) = excess (project g) :=
  gap_gapInv (excess_nonneg _ (norm_det_project g))

/-- A representative whose positive central scale and Cartan parameter are rescaled by `c`. -/
def radialRep (c : ℝ) (g : G) : G :=
  dilate (c * log (radius g)) (shear (√(gap (c * distanceParam g)) : 𝕜))

theorem continuous_radialRep (c : ℝ) : Continuous (radialRep (𝕜 := 𝕜) c) := by
  have hg : Continuous gap := by unfold gap; fun_prop
  exact continuous_dilate.comp ((continuous_const.mul (continuous_radius.log
    (fun g => (radius_pos g).ne'))).prodMk (continuous_shear.comp (RCLike.continuous_ofReal.comp
      (hg.comp (continuous_const.mul continuous_distanceParam)).sqrt)))

@[simp] theorem log_radius_radialRep (c : ℝ) (g : G) :
    log (radius (radialRep c g)) = c * log (radius g) := by
  rw [radialRep, radius_dilate]
  simp [radius]

theorem distanceParam_radialRep {c : ℝ} (hc : 0 ≤ c) (g : G) :
    distanceParam (radialRep c g) = c * distanceParam g := by
  conv_lhs => rw [distanceParam, radialRep, project_dilate, project_shear, excess_shear,
    RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (gap_nonneg _), gapInv_gap (mul_nonneg hc (distanceParam_nonneg g))]

theorem radialRep_mul (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (g : G) :
    radialRep b (radialRep c g) = radialRep (b * c) g := by
  rw [radialRep, log_radius_radialRep, distanceParam_radialRep hc, ← mul_assoc, ← mul_assoc]
  rfl

theorem radialRep_one (g : G) : ∃ k l : U, g = Unitary.toUnits k * radialRep 1 g * Unitary.toUnits l := by
  obtain ⟨k,l,h⟩ := exists_shear_pair _ (norm_det_project g)
  refine ⟨k,l,?_⟩
  rw [radialRep, one_mul, one_mul, gap_distanceParam]
  conv_lhs => rw [← dilate_project g, h]
  apply Units.ext
  simp only [Units.val_mul, dilate, mul_smul_comm, smul_mul_assoc]

/-- Complex radial transfer, including the change of scale in the centre. -/
def radialTransfer (n : ℕ) (f : G → ℂ) (g : G) : ℂ :=
  (powerJac n (distanceParam g / n))⁻¹ • f (radialRep (n : ℝ)⁻¹ g)

theorem continuous_radialTransfer {n : ℕ} (hn : 0 < n) {f : G → ℂ} (hf : Continuous f) :
    Continuous (radialTransfer n f) :=
  (((continuous_powerJac n).comp (continuous_distanceParam.div_const _)).inv₀
    (fun _ => (powerJac_pos hn _).ne')).smul (hf.comp (continuous_radialRep _))

theorem hasCompactSupport_radialTransfer {n : ℕ} (hn : 0 < n) {f : G → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (radialTransfer n f) := by
  have hU : IsCompact (Set.range (fun k : U => Unitary.toUnits k)) := by
    apply isCompact_range
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
    exact continuous_subtype_val
  apply HasCompactSupport.of_support_subset_isCompact
    ((hU.mul (hf.isCompact.image (continuous_radialRep n))).mul hU)
  intro g hg
  have h : f (radialRep (n : ℝ)⁻¹ g) ≠ 0 := by
    intro h
    apply hg
    rw [radialTransfer, h, smul_zero]
  obtain ⟨k,l,he⟩ := radialRep_one g
  refine ⟨_, ⟨_, mem_range_self k, _, ⟨_, subset_tsupport _ h, rfl⟩, rfl⟩, _, mem_range_self l, ?_⟩
  rw [radialRep_mul _ (by positivity), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  exact he.symm

/-- The radial test on the slice of fixed logarithmic central scale. -/
def profile (f : G → ℂ) (s r : ℝ) : ℂ := f (dilate s (shear (√r : 𝕜)))

theorem eq_profile {f : G → ℂ}
    (hf : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g) (g : G) :
    f g = profile f (log (radius g)) (excess (project g)) := by
  obtain ⟨k,l,h⟩ := radialRep_one g
  exact (congrArg f h).trans ((hf k l _).trans (by
    rw [radialRep, one_mul, one_mul, gap_distanceParam, profile]))

theorem radialTransfer_eq_powerDensity {n : ℕ} (hn : 0 < n) (f : G → ℂ) (s : ℝ) (g : G)
    (hg : log (radius g) = n * s) :
    radialTransfer n f g = powerDensity n (profile f s) (excess (project g)) := by
  simp only [radialTransfer, powerDensity, distanceParam, radialRep, hg,
    inv_mul_cancel_left₀ (show (n : ℝ) ≠ 0 by positivity), profile, div_eq_inv_mul]

theorem radialTransfer_center {n : ℕ} (hn : 0 < n) (f : G → ℂ) (s : ℝ) :
    radialTransfer n f (dilate (n * s) 1) = ((n : ℝ) ^ 2)⁻¹ • f (dilate s 1) := by
  have h : log (radius (dilate (n * s) (1 : G))) = n * s := by
    rw [radius_dilate, radius_one, mul_one, log_exp]
  rw [radialTransfer_eq_powerDensity hn f s _ h, project_dilate, map_one,
    show excess (1 : G) = gap (n * 0) by norm_num [excess], powerDensity_gap hn _ le_rfl,
    powerJac_zero, gap_zero, profile, Real.sqrt_zero, RCLike.ofReal_zero, shear_zero]

open MeasureTheory

/-- Upper triangular slice with off-diagonal variable normalized by the central scale. -/
def triangle (a b : 𝕜ˣ) (z : 𝕜) : G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : 𝕜), (√(‖(a : 𝕜)‖ * ‖(b : 𝕜)‖) : 𝕜) * z;
    0, (b : 𝕜)] (by simp [Matrix.det_fin_two, a.ne_zero, b.ne_zero])

theorem triangle_val (a b : 𝕜ˣ) (z : 𝕜) : (triangle a b z).val =
    !![(a : 𝕜), (√(‖(a : 𝕜)‖ * ‖(b : 𝕜)‖) : 𝕜) * z; 0, (b : 𝕜)] := rfl

theorem radius_triangle (a b : 𝕜ˣ) (z : 𝕜) :
    radius (triangle a b z) = √(‖(a : 𝕜)‖ * ‖(b : 𝕜)‖) := by
  simp [radius, triangle_val, Matrix.det_fin_two, norm_mul]

theorem excess_triangle (a b : 𝕜ˣ) (z : 𝕜) :
    excess (project (triangle a b z)) = gap (log (‖(a : 𝕜)‖ / ‖(b : 𝕜)‖)) + ‖z‖ ^ 2 := by
  have ha := norm_pos_iff.mpr a.ne_zero
  have hb := norm_pos_iff.mpr b.ne_zero
  have hp := mul_pos ha hb
  simp only [excess, project_val, radius_triangle, triangle_val, Matrix.smul_apply, norm_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hp), Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_zero, norm_mul, RCLike.norm_ofReal, mul_pow, inv_pow, Real.sq_sqrt hp.le,
    gap, cosh_eq, exp_neg, exp_log (div_pos ha hb)]
  field_simp
  ring

theorem integral_triangle_radialTransfer [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (ν : Measure 𝕜) [ν.IsAddHaarMeasure] (hd : Module.finrank ℝ 𝕜 = 2) {n : ℕ} (hn : 0 < n)
    {f : G → ℂ} (hf : ∀ (k l : U) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g)
    (a b : 𝕜ˣ) :
    (∫ z, radialTransfer n f (triangle (a ^ n) (b ^ n) z) ∂ν) = ∫ z, f (triangle a b z) ∂ν := by
  let s := log (√(‖(a : 𝕜)‖ * ‖(b : 𝕜)‖))
  have hr (z : 𝕜) : log (radius (triangle (a ^ n) (b ^ n) z)) = n * s := by
    rw [radius_triangle, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, norm_pow, norm_pow,
      ← mul_pow, Real.log_sqrt (by positivity), log_pow]
    unfold s
    rw [Real.log_sqrt (by positivity)]
    ring
  have ht (z : 𝕜) : f (triangle a b z) =
      profile f s (gap (log (‖(a : 𝕜)‖ / ‖(b : 𝕜)‖)) + ‖z‖ ^ 2) := by
    rw [eq_profile hf (triangle a b z), radius_triangle, excess_triangle]
  simp only [fun z => radialTransfer_eq_powerDensity hn f s _ (hr z), excess_triangle,
    Units.val_pow_eq_pow_val, norm_pow, ← div_pow, log_pow, ht]
  exact integral_powerDensity ν hd hn _ _

theorem integrable_triangle [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (ν : Measure 𝕜) [ν.IsAddHaarMeasure] {f : G → ℂ} (hf : Continuous f)
    (hs : HasCompactSupport f) (a b : 𝕜ˣ) : Integrable (fun z => f (triangle a b z)) ν := by
  have h : Continuous (triangle a b) := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [triangle_val] <;> fun_prop
  let c := (√(‖(a : 𝕜)‖ * ‖(b : 𝕜)‖) : 𝕜)
  have hc : c ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (mul_pos (norm_pos_iff.mpr a.ne_zero) (norm_pos_iff.mpr b.ne_zero))).ne'
  apply (hf.comp h).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (hs.isCompact.image (show Continuous (fun g : G => c⁻¹ * g.val 0 1) by fun_prop))
  intro z hz
  exact ⟨_, subset_tsupport _ hz, show c⁻¹ * (c * z) = z from inv_mul_cancel_left₀ hc _⟩

end Langlands.KazhdanPatterson.KPArchRadial
