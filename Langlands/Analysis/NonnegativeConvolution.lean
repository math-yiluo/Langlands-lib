import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Convolution of nonnegative densities -/

noncomputable section

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Pointwise convolution of extended nonnegative densities for a left invariant measure. -/
def nonnegativeConvolution (μ : Measure G) (f g : G → ℝ≥0∞) (z : G) : ℝ≥0∞ :=
  MeasureTheory.mlconvolution f g μ z

theorem nonnegativeConvolution_mono (μ : Measure G) {f g f' g' : G → ℝ≥0∞}
    (hf : f ≤ f') (hg : g ≤ g') :
    nonnegativeConvolution μ f g ≤ nonnegativeConvolution μ f' g' :=
  fun _ => lintegral_mono fun _ => mul_le_mul' (hf _) (hg _)

theorem nonnegativeConvolution_rightInvariant (μ : Measure G) {f g : G → ℝ≥0∞} {k : G}
    (hg : ∀ x, g (x * k) = g x) (z : G) :
    nonnegativeConvolution μ f g (z * k) = nonnegativeConvolution μ f g z := by
  unfold nonnegativeConvolution MeasureTheory.mlconvolution
  simp only [← mul_assoc, hg]

theorem measurable_nonnegativeConvolution [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [SFinite μ]
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (nonnegativeConvolution μ f g) :=
  MeasureTheory.measurable_mlconvolution μ hf hg

variable (μ : Measure G)

/-- Tonelli's identity for convolution against a nonnegative measurable weight. -/
def NonnegativeConvolutionIntegralStatement [MeasurableMul₂ G] [MeasurableInv G]
    [SFinite μ] [Measure.IsMulLeftInvariant μ] : Prop :=
  ∀ (f g w : G → ℝ≥0∞), Measurable f → Measurable g → Measurable w →
    (∫⁻ z, nonnegativeConvolution μ f g z * w z ∂μ) =
      ∫⁻ x, f x * (∫⁻ y, g y * w (x * y) ∂μ) ∂μ

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [Measure.IsMulLeftInvariant μ]

theorem nonnegativeConvolutionIntegral : NonnegativeConvolutionIntegralStatement μ := by
  intro f g w hf hg hw
  calc
    _ = ∫⁻ z, ∫⁻ x, f x * g (x⁻¹ * z) * w z ∂μ ∂μ := by
      refine lintegral_congr fun z => ?_
      exact (lintegral_mul_const (w z) (by fun_prop)).symm
    _ = ∫⁻ x, ∫⁻ z, f x * (g (x⁻¹ * z) * w z) ∂μ ∂μ := by
      simp only [← mul_assoc]
      exact lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
      refine lintegral_congr fun x => ?_
      rw [lintegral_const_mul _ (by fun_prop)]
      congr 1
      rw [← lintegral_mul_left_eq_self (fun z => g (x⁻¹ * z) * w z) x]
      simp

theorem nonnegativeConvolution_assoc {f g h : G → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    nonnegativeConvolution μ (nonnegativeConvolution μ f g) h =
      nonnegativeConvolution μ f (nonnegativeConvolution μ g h) :=
  (MeasureTheory.mlconvolution_assoc (μ := μ) hf hg hh).symm

omit [MeasurableInv G] [SFinite μ] in
theorem nonnegativeConvolution_inv (f g : G → ℝ≥0∞) (z : G) :
    nonnegativeConvolution μ f g z⁻¹ =
      nonnegativeConvolution μ (fun x => g x⁻¹) (fun x => f x⁻¹) z := by
  unfold nonnegativeConvolution MeasureTheory.mlconvolution
  rw [← lintegral_mul_left_eq_self (fun x => f x * g (x⁻¹ * z⁻¹)) z⁻¹]
  simp [mul_inv_rev, mul_assoc, mul_comm]

theorem nonnegativeConvolution_mass {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, nonnegativeConvolution μ f g z ∂μ) = (∫⁻ x, f x ∂μ) * (∫⁻ y, g y ∂μ) := by
  simpa only [mul_one, lintegral_mul_const _ hf] using
    nonnegativeConvolutionIntegral μ f g (fun _ => 1) hf hg measurable_const

omit [MeasurableInv G] [SFinite μ] in
theorem nonnegativeConvolution_leftInvariant {f g : G → ℝ≥0∞} {k : G}
    (hf : ∀ x, f (k * x) = f x) (z : G) :
    nonnegativeConvolution μ f g (k * z) = nonnegativeConvolution μ f g z := by
  unfold nonnegativeConvolution MeasureTheory.mlconvolution
  rw [← lintegral_mul_left_eq_self (fun x => f x * g (x⁻¹ * (k * z))) k]
  simp [hf, mul_inv_rev, mul_assoc]

end Langlands.Analysis
