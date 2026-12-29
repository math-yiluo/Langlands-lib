import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergMoments
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexConvolution

/-! # Compact convolution on the three-sphere for the Heisenberg radical -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.Archimedean.RealBlockFourierFinite
open ComplexKernel (SU row row_apply power pairing pairing_apply)
open private shift shift_pair from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexConvolution
open _root_.MeasureTheory
open scoped ComplexKernel Matrix ComplexConjugate Real

private theorem phase_unit (θ : ℝ) : expMode 1 θ * conj (expMode 1 θ) = 1 := by
  rw [expMode, ← Complex.exp_conj, ← Complex.exp_add]
  simp

private theorem phase_sum (θ : ℝ) :
    expMode 1 (θ - π / 2) + conj (expMode 1 (θ - π / 2)) = 2 * Real.sin θ := by
  rw [expMode, Int.cast_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_sub_pi_div_two]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem entry_norm (x : ℂ × ℝ) :
    entry x * conj (entry x) * (1 + x.1 * conj x.1) = entry x + conj (entry x) := by
  let d : ℂ := ((1 + ‖x.1‖ ^ 2 : ℝ) : ℂ)
  have h : 1 + x.1 * conj x.1 = d := by simp [d, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let z := expMode 1 (x.2 - π / 2)
  have he : entry x = 2 * Real.sin x.2 * z / d := rfl
  have hc : conj d = d := Complex.conj_ofReal _
  rw [h, he, map_div₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, hc,
    div_mul_div_comm, mul_mul_mul_comm, phase_unit, mul_one, ← add_div, ← mul_add, phase_sum]
  field_simp

private def mat (x : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![entry x - 1, entry x * x.1; -conj (entry x * x.1), conj (entry x - 1)]

private theorem mat_det (x : ℂ × ℝ) : (mat x).det = 1 := by
  simp [mat, Matrix.det_fin_two]
  linear_combination entry_norm x

/-- Special unitary coordinate for the compact factor of a rank-one integral. -/
def chart (x : ℂ × ℝ) : SU := ⟨mat x, by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have h : star (mat x) = (mat x).adjugate := by
    rw [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  exact ⟨by rw [h, Matrix.mul_adjugate, mat_det, one_smul], mat_det x⟩⟩

theorem chart_val (x : ℂ × ℝ) : (chart x).val =
    !![entry x - 1, entry x * x.1; -conj (entry x * x.1), conj (entry x - 1)] := rfl

theorem continuous_chart : Continuous chart := by
  have he : Continuous entry := by
    unfold entry
    apply Continuous.div
    · unfold expMode; fun_prop
    · fun_prop
    · intro x; exact Complex.ofReal_ne_zero.mpr (by positivity)
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [mat] <;> fun_prop

private theorem row_first (v : Fin 2 → ℂ) (k : SU) (x : ℂ × ℝ) :
    row 0 v (chart x * k) + row 0 v k = entry x * (row 0 v k + row 1 v k * x.1) := by
  simp [row_apply, Submonoid.coe_mul, chart_val, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem row_second (v : Fin 2 → ℂ) (k : SU) (x : ℂ × ℝ) :
    row 1 v (chart x * k) + row 1 v k = conj (entry x) * (row 1 v k - row 0 v k * conj x.1) := by
  simp [row_apply, Submonoid.coe_mul, chart_val, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem int_shift (m : ℤ) {s : ℂ} (hs : 0 < s.re) {u : ℂ × ℝ → SU} (hu : Continuous u)
    (f : C(SU, ℂ)) : Integrable (fun x => weight m s x • shift f (u x)) reference := by
  have hr := integrable_weight m hs
  have hc := (shift f).continuous.comp hu
  refine (hr.norm.mul_const ‖f‖).mono' (hr.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun k => f.norm_coe_le_norm _

/-- Compact operator for the measure with coefficient four in these coordinates. -/
def convolution (m : ℤ) (s : ℂ) (f : C(SU, ℂ)) : C(SU, ℂ) :=
  (4 : ℂ) • ∫ x, weight m s x • shift f (chart x)⁻¹ ∂reference

theorem convolution_apply (m : ℤ) {s : ℂ} (hs : 0 < s.re) (f : C(SU, ℂ)) (k : SU) :
    convolution m s f k = 4 * ∫ x, weight m s x * f ((chart x)⁻¹ * k) ∂reference := by
  rw [convolution, ContinuousMap.smul_apply, ContinuousMap.integral_apply
    (int_shift m hs (u := fun x => (chart x)⁻¹) continuous_chart.inv f)]
  rfl

private theorem int_eval (m : ℤ) {s : ℂ} (hs : 0 < s.re) (k : SU) (f : C(SU, ℂ)) :
    Integrable (fun x => weight m s x * f (chart x * k)) reference := by
  have hi := integrable_weight m hs
  have hc := f.continuous.comp (continuous_chart.mul (continuous_const (y := k)))
  refine (hi.norm.mul_const ‖f‖).mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

private def moment (m : ℤ) {s : ℂ} (hs : 0 < s.re) (k : SU) : C(SU, ℂ) →ₗ[ℂ] ℂ where
  toFun f := 4 * ∫ x, weight m s x * f (chart x * k) ∂reference
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add]
    rw [integral_add (int_eval m hs k f) (int_eval m hs k g), mul_add]
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
    rw [integral_const_mul]
    ring

private theorem dual_power {m : ℤ} {e : Fin 2} (he : Even (m + 1 - (e.val : ℤ)))
    {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0) (v : Fin 2 → ℂ) (p q : ℕ) :
    (4 : ℂ) • (∫ x, weight m s x • shift (power v p q) (chart x) ∂reference) =
      eigenvalue m e p q s • power v p q := by
  ext k
  rw [ContinuousMap.smul_apply, ContinuousMap.integral_apply (int_shift m hs continuous_chart _)]
  change moment m hs k (row 0 v ^ p * row 1 v ^ q) =
    eigenvalue m e p q s * (row 0 v k ^ p * row 1 v k ^ q)
  apply unshift_rows _ _ _ hn m e (row 0 v k) (row 1 v k)
  intro i j
  have const_apply (z : ℂ) (u : SU) : algebraMap ℂ C(SU, ℂ) z u = z := rfl
  simp only [moment, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ContinuousMap.add_apply, const_apply, row_first, row_second]
  exact translated he (row 0 v k) (row 1 v k) i j hs hn

theorem pairing_convolution (μ : Measure SU) [μ.IsHaarMeasure]
    {m : ℤ} {e : Fin 2} (he : Even (m + 1 - (e.val : ℤ)))
    {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0)
    (v : Fin 2 → ℂ) (p q : ℕ) (f : C(SU, ℂ)) :
    pairing μ (power v p q) (convolution m s f) = eigenvalue m e p q s * pairing μ (power v p q) f := by
  have h := congrArg (pairing μ f) (dual_power he hs hn v p q)
  rw [map_smul, ← ContinuousLinearMap.integral_comp_comm _ (int_shift m hs continuous_chart _),
    map_smul] at h
  rw [convolution, map_smul, ← ContinuousLinearMap.integral_comp_comm _
    (int_shift m hs (u := fun x => (chart x)⁻¹) continuous_chart.inv _)]
  simp_rw [map_smul, shift_pair]
  simp_rw [map_smul] at h
  rw [h]
  simp only [smul_eq_mul, pairing_apply, mul_comm]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
