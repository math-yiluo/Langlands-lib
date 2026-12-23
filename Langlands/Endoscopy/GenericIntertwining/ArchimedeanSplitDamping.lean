import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitOperator

/-! # A family of split sections and continuation of its Jacquet integral -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier.Split

open Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis MeasureTheory Filter
  Complex SL2
open scoped _root_.Topology

variable {F : Type*} [NontriviallyNormedField F] {f : G F → ℂ} {a : ℝ}

/-- Logarithm of the squared length of the bottom row. -/
def rowHeight (g : G F) : ℝ := Real.log (‖g.val 1 0‖ ^ 2 + ‖g.val 1 1‖ ^ 2)

private theorem row_pos (g : G F) : 0 < ‖g.val 1 0‖ ^ 2 + ‖g.val 1 1‖ ^ 2 := by
  by_cases h : g.val 1 0 = 0
  · have h' : g.val 1 1 ≠ 0 := by
      intro he
      have hd : g.val.det = 1 := g.property
      rw [Matrix.det_fin_two, h, he] at hd
      simp at hd
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h'))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) (sq_nonneg _)

theorem continuous_rowHeight : Continuous (rowHeight : G F → ℝ) := by
  have hc : Continuous (fun g : G F => g.val) := continuous_subtype_val
  exact (((hc.matrix_elem 1 0).norm.pow 2).add
    ((hc.matrix_elem 1 1).norm.pow 2)).log fun g => (row_pos g).ne'

theorem rowHeight_chart (x : F) : rowHeight (chart x) = height x := by
  simp [rowHeight, chart_matrix, height]

theorem rowHeight_upper (x : Fˣ) (y : F) (g : G F) :
    rowHeight ((upper x y).val * g) = rowHeight g - 2 * Real.log ‖(x : F)‖ := by
  have he (i : Fin 2) : ((upper x y).val * g : G F).val 1 i = (x : F)⁻¹ * g.val 1 i := by
    change ((sl2Diag x * sl2Upper y * g : G F) : Matrix (Fin 2) (Fin 2) F) 1 i = _
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp [sl2Diag, sl2Upper, Matrix.mul_apply,
      Fin.sum_univ_two, Units.val_inv_eq_inv_val]
  have hx := norm_ne_zero_iff.mpr x.ne_zero
  unfold rowHeight
  rw [he, he, norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, ← mul_add,
    Real.log_mul (by positivity) (row_pos g).ne', Real.log_pow, Real.log_inv]
  push_cast
  ring

/-- Twisting by the bottom row leaves the values on the unit row locus unchanged. -/
def deform (z : ℂ) (f : G F → ℂ) (g : G F) : ℂ := exp (-z * (rowHeight g : ℂ)) * f g

theorem continuous_deform (hf : Continuous f) (z : ℂ) : Continuous (deform z f) :=
  (continuous_const.mul (continuous_ofReal.comp continuous_rowHeight)).cexp.mul hf

theorem deform_zero : deform 0 f = f := by ext; simp [deform]

theorem deform_unit (z : ℂ) {g : G F} (hg : ‖g.val 1 0‖ ^ 2 + ‖g.val 1 1‖ ^ 2 = 1) :
    deform z f g = f g := by simp [deform, rowHeight, hg]

private theorem deform_upper (z : ℂ) (x : Fˣ) (y : F) (g : G F) :
    exp (-z * (rowHeight ((upper x y).val * g) : ℂ)) =
      (‖(x : F)‖ : ℂ) ^ (2 * z) * exp (-z * (rowHeight g : ℂ)) := by
  have hx : (‖(x : F)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr x.ne_zero
  rw [rowHeight_upper, cpow_def_of_ne_zero hx, ← ofReal_log (norm_nonneg _), ← exp_add]
  push_cast
  congr 1
  ring

theorem UpperNorm.deform (h : UpperNorm a f) (z : ℂ) :
    UpperNorm (a + 2 * z.re) (Split.deform z f) := by
  intro x y g
  have hx := norm_pos_iff.mpr x.ne_zero
  rw [Split.deform, deform_upper, norm_mul, norm_mul, h, norm_cpow_eq_rpow_re_of_pos hx,
    Split.deform, norm_mul, Real.rpow_add hx]
  simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  ring

theorem UpperLaw.deform {m : ℕ} {χ : Fˣ → ℂˣ} {s : ℂ} (h : UpperLaw m χ s f)
    (hm : m ≠ 0) (z : ℂ) : UpperLaw m χ (s + 2 * z / m) (Split.deform z f) := by
  intro x y g
  have hx : (‖(x : F)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr x.ne_zero
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [Split.deform, deform_upper, h, Split.deform,
    show (m : ℂ) * (s + 2 * z / m + 1) = 2 * z + m * (s + 1) by field_simp; ring,
    cpow_add _ _ hx]
  ring

variable (ψ : UnitaryAdditiveCharacter F)

theorem damped_eq (z : ℂ) (x : F) :
    damped ψ f height z x = deform z f (chart x) * ψ.complex (-x) := by
  rw [damped, deform, rowHeight_chart, mul_assoc]

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : AdditiveHaarMeasure F)

theorem UpperNorm.damped_integrable (h : UpperNorm a f) (hf : Continuous f)
    {z : ℂ} (hz : (Module.finrank ℝ F : ℝ) < a + 2 * z.re) :
    Integrable (damped ψ f height z) μ.measure := by
  have hc := (continuous_deform hf z).comp continuous_chart
  have hi := (h.deform z).integrable μ.measure (continuous_deform hf z) hz
  rw [funext (damped_eq (f := f) ψ z)]
  refine hi.mono (hc.mul (ψ.continuous_complex.comp continuous_neg)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp

/-- The quotient of translated integrals continues the damped integral to the boundary. -/
theorem UpperNorm.continuation (h : UpperNorm a f) (hf : Continuous f)
    (ha : (Module.finrank ℝ F : ℝ) - 1 < a) {t : F} (ht : ψ.complex t ≠ 1)
    (hd : Integrable (SL2.difference t f ∘ chart) μ.measure) :
    ∃ J, Continuation ψ μ f height J := by
  let A := fun x : F => f (chart x) * ψ.complex (-x)
  let B := fun x : F => f (chart (x + t)) * ψ.complex (-x)
  let L := fun x : F => height (x + t)
  have hc := hf.comp continuous_chart
  have hψ := ψ.continuous_complex.comp continuous_neg
  have hA : Continuous A := hc.mul hψ
  have hB : Continuous B := (hc.comp (continuous_id.add continuous_const)).mul hψ
  have hb : DifferenceBounds μ.measure A B height L := by
    refine ⟨hA.measurable, hB.measurable, continuous_height.measurable,
      continuous_height.measurable.comp (measurable_id.add_const t), height_nonneg,
      fun x => height_nonneg _, ?_, ?_⟩
    · refine hd.mono (hA.sub hB).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      simp only [A, B, ← sub_mul, norm_mul, ψ.norm_complex, mul_one, Function.comp_apply,
        SL2.difference, chart_mul_upper, le_refl]
    · simpa only [B, L, norm_mul, ψ.norm_complex, mul_one] using h.moment μ.measure hf ha t
  let I := fun z => ∫ x, DifferenceBounds.integrand A B height L z x ∂μ.measure
  refine ⟨fun z => (1 - ψ.complex t)⁻¹ * I z, analyticOnNhd_const.mul hb.analytic,
    continuousWithinAt_const.mul hb.continuous_zero, 1, by simp, ?_⟩
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 / 2 < (1 : ℂ).re by norm_num))] with z hz
  have hi := h.damped_integrable ψ μ hf (z := z) (by change 1 / 2 < z.re at hz; linarith)
  refine ⟨hi, ?_⟩
  have he (x : F) : DifferenceBounds.integrand A B height L z x =
      damped ψ f height z x - ψ.complex t * damped ψ f height z (x + t) := by
    have hp : ψ.complex (-x) = ψ.complex t * ψ.complex (-(x + t)) := by
      rw [← AddChar.map_add_eq_mul, show t + -(x + t) = -x by abel]
    simp only [DifferenceBounds.integrand, A, B, L, damped, hp]
    ring
  dsimp only [I]
  simp_rw [he]
  rw [integral_sub hi ((hi.comp_add_right t).const_mul _), integral_const_mul,
    integral_add_right_eq_self, ← one_sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr ht.symm)]

end Langlands.Endoscopy.GenericIntertwining.RootFourier.Split
