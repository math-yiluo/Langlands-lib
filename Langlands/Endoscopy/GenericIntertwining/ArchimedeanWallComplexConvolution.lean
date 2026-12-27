import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexMoments

/-! # Complex rank-one convolution in the compact group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel

open _root_.MeasureTheory Langlands.Archimedean.ComplexUnitary
open scoped Matrix ComplexConjugate

private def mat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / (chartRadius z : ℂ), z / (chartRadius z : ℂ);
     -conj z / (chartRadius z : ℂ), 1 / (chartRadius z : ℂ)]

private theorem mat_det (z : ℂ) : (mat z).det = 1 := by
  have hr : (chartRadius z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chartRadius_pos z).ne'
  have hs : (chartRadius z : ℂ)^2 = 1 + z * conj z := by
    rw [← Complex.ofReal_pow, chartRadius_sq, chartNormSq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp [mat, Matrix.det_fin_two]
  field_simp
  linear_combination -hs

/-- Compact matrix for the planar chart, with inverse acting on the input function. -/
def chart (z : ℂ) : SU := ⟨mat z, by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have h : star (mat z) = (mat z).adjugate := by
    rw [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, neg_div]
  exact ⟨by rw [h, Matrix.mul_adjugate, mat_det, one_smul], mat_det z⟩⟩

theorem chart_val (z : ℂ) : (chart z).val =
    !![1 / (chartRadius z : ℂ), z / (chartRadius z : ℂ);
     -conj z / (chartRadius z : ℂ), 1 / (chartRadius z : ℂ)] := rfl

theorem continuous_chart : Continuous chart := by
  have hc : Continuous (fun z => (chartRadius z : ℂ)) := by unfold chartRadius chartNormSq; fun_prop
  have hn (z : ℂ) : (chartRadius z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chartRadius_pos z).ne'
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [mat] <;>
    first | exact continuous_const.div hc hn | exact continuous_id.div hc hn |
      exact Complex.continuous_conj.neg.div hc hn

private theorem power_chart (v : Fin 2 → ℂ) (p q : ℕ) (k : SU) (z : ℂ) :
    power v p q (chart z * k) =
      ((row 0 v k + row 1 v k * z) / (chartRadius z : ℂ)) ^ p *
      ((row 1 v k - row 0 v k * conj z) / (chartRadius z : ℂ)) ^ q := by
  rw [power_apply]
  congr 2 <;> simp [row_apply, Submonoid.coe_mul, chart_val, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def shift (f : C(SU, ℂ)) : C(SU, C(SU, ℂ)) :=
  ContinuousMap.curry ⟨fun p => f (p.1 * p.2), f.continuous.comp (continuous_fst.mul continuous_snd)⟩

private theorem int_shift {s : ℂ} (hs : 0 < s.re) {u : ℂ → SU} (hu : Continuous u)
    (f : C(SU, ℂ)) : Integrable (fun z => swapRadial s z • shift f (u z)) := by
  have hr : Integrable (swapRadial s) := by simpa using integrable_radial 0 0 0 0 hs
  have hc := (shift f).continuous.comp hu
  refine (hr.norm.mul_const ‖f‖).mono' (hr.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun k => f.norm_coe_le_norm _

/-- The complex root integral in compact coordinates for twice planar volume. -/
def convolution (s : ℂ) (f : C(SU, ℂ)) : C(SU, ℂ) :=
  (2 : ℂ) • ∫ z : ℂ, swapRadial s z • shift f (chart z)⁻¹

theorem convolution_apply {s : ℂ} (hs : 0 < s.re) (f : C(SU, ℂ)) (k : SU) :
    convolution s f k = 2 * ∫ z : ℂ, swapRadial s z * f ((chart z)⁻¹ * k) := by
  rw [convolution, ContinuousMap.smul_apply, ContinuousMap.integral_apply
    (int_shift (u := fun z => (chart z)⁻¹) hs continuous_chart.inv f)]
  rfl

private theorem dual_power {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0)
    (v : Fin 2 → ℂ) (p q : ℕ) :
    (2 : ℂ) • (∫ z, swapRadial s z • shift (power v p q) (chart z)) =
      eigenvalue p q s • power v p q := by
  ext k
  rw [ContinuousMap.smul_apply, ContinuousMap.integral_apply (int_shift hs continuous_chart _)]
  change 2 * (∫ z : ℂ, swapRadial s z * power v p q (chart z * k)) = eigenvalue p q s * power v p q k
  simp_rw [power_chart]
  exact integral_radial _ _ p q hs hn

variable (μ : Measure SU) [μ.IsHaarMeasure]

private theorem shift_pair (f g : C(SU, ℂ)) (a : SU) :
    pairing μ g (shift f a⁻¹) = pairing μ f (shift g a) := by
  change (∫ k, g k * f (a⁻¹ * k) ∂μ) = ∫ k, f k * g (a * k) ∂μ
  rw [← integral_mul_left_eq_self (μ := μ) (fun k => g k * f (a⁻¹ * k)) a]
  simp only [inv_mul_cancel_left, mul_comm]

theorem pairing_convolution {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0)
    (v : Fin 2 → ℂ) (p q : ℕ) (f : C(SU, ℂ)) :
    pairing μ (power v p q) (convolution s f) = eigenvalue p q s * pairing μ (power v p q) f := by
  have h := congrArg (pairing μ f) (dual_power hs hn v p q)
  rw [map_smul, ← ContinuousLinearMap.integral_comp_comm _ (int_shift hs continuous_chart _),
    map_smul] at h
  rw [convolution, map_smul, ← ContinuousLinearMap.integral_comp_comm _
    (int_shift (u := fun z => (chart z)⁻¹) hs continuous_chart.inv _)]
  simp_rw [map_smul, shift_pair]
  simp_rw [map_smul] at h
  rw [h]
  simp only [smul_eq_mul, pairing_apply, mul_comm]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel
