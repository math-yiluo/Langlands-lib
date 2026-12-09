import Langlands.Analysis.ConvolutionIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Multiplicative convolution of continuous functions of compact support -/

noncomputable section

open Function MeasureTheory Set
open scoped CompactlySupported Pointwise

set_option autoImplicit false

namespace Langlands.Analysis

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [RCLike 𝕜] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- Left-Haar convolution with continuous compactly supported output. -/
def compactlySupportedMulConvolution (f g : C_c(G, 𝕜)) : C_c(G, 𝕜) where
  toFun x := ∫ y, f y * g (y⁻¹ * x) ∂μ
  continuous_toFun := by
    have hcont : Continuous (uncurry fun (x y : G) => f y * g (y⁻¹ * x)) :=
      (f.continuous.comp continuous_snd).mul
        (g.continuous.comp (continuous_snd.inv.mul continuous_fst))
    have hint (x : G) :
        (∫ y in tsupport f, f y * g (y⁻¹ * x) ∂μ) = ∫ y, f y * g (y⁻¹ * x) ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    simp_rw [← hint]
    exact continuous_parametric_integral_of_continuous hcont f.hasCompactSupport
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.mul g.hasCompactSupport) ?_
    intro x hx
    by_contra h
    apply hx
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun y => by
      by_contra hne
      have hf : y ∈ tsupport f := subset_tsupport f (left_ne_zero_of_mul hne)
      have hg : y⁻¹ * x ∈ tsupport g := subset_tsupport g (right_ne_zero_of_mul hne)
      exact h ⟨y, hf, y⁻¹ * x, hg, mul_inv_cancel_left y x⟩

@[simp]
theorem compactlySupportedMulConvolution_apply (f g : C_c(G, 𝕜)) (x : G) :
    compactlySupportedMulConvolution μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ :=
  rfl

theorem compactlySupportedMulConvolution_eq_convolutionIntegral (f g : C_c(G, ℂ)) :
    ⇑(compactlySupportedMulConvolution μ f g) = Langlands.Hecke.convolutionIntegral μ f g :=
  rfl

theorem compactlySupportedMulConvolution_nonneg (f g : C_c(G, ℝ))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ compactlySupportedMulConvolution μ f g x :=
  integral_nonneg fun y => mul_nonneg (hf y) (hg _)

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem integrable_compactlySupportedMulConvolution_integrand (f : C_c(G, 𝕜))
    {g : G → 𝕜} (hg : Continuous g) (x : G) :
    Integrable (fun y => f y * g (y⁻¹ * x)) μ := by
  have hc : Continuous (fun y => f y * g (y⁻¹ * x)) :=
    f.continuous.mul (hg.comp (continuous_inv.mul continuous_const))
  exact hc.integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

theorem norm_compactlySupportedMulConvolution_le (f g : C_c(G, 𝕜)) (F H : C_c(G, ℝ))
    (hf : ∀ x, ‖f x‖ ≤ F x) (hg : ∀ x, ‖g x‖ ≤ H x) (x : G) :
    ‖compactlySupportedMulConvolution μ f g x‖ ≤ compactlySupportedMulConvolution μ F H x := by
  simp only [compactlySupportedMulConvolution_apply]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (integrable_compactlySupportedMulConvolution_integrand μ f g.continuous x).norm
    (integrable_compactlySupportedMulConvolution_integrand μ F H.continuous x) fun y => ?_
  rw [norm_mul]
  exact mul_le_mul (hf y) (hg _) (norm_nonneg _) ((norm_nonneg _).trans (hf y))

variable [SigmaFinite μ] [μ.IsMulLeftInvariant]

/-- Integrating convolution against a continuous weight gives the product integral with the
weight evaluated on the ordered product. -/
theorem integral_compactlySupportedMulConvolution_mul (f g : C_c(G, 𝕜)) {w : G → 𝕜}
    (hw : Continuous w) :
    ∫ x, compactlySupportedMulConvolution μ f g x * w x ∂μ =
      ∫ y, ∫ z, f y * g z * w (y * z) ∂μ ∂μ := by
  let F (y x : G) := f y * g (y⁻¹ * x) * w x
  have hc : Continuous (uncurry F) := by
    exact ((f.continuous.comp continuous_fst).mul
      (g.continuous.comp (continuous_fst.inv.mul continuous_snd))).mul
        (hw.comp continuous_snd)
  have ht : HasCompactSupport (fun p : G × G => f p.1 * g p.2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.prod g.hasCompactSupport) ?_
    exact fun p hp => ⟨subset_tsupport f (left_ne_zero_of_mul hp),
      subset_tsupport g (right_ne_zero_of_mul hp)⟩
  have hs : HasCompactSupport (uncurry F) :=
    (ht.comp_homeomorph (Homeomorph.shearMulRight G).symm).mul_right
  calc
    _ = ∫ x, ∫ y, F y x ∂μ ∂μ := by
      simp only [F, compactlySupportedMulConvolution_apply, integral_mul_const]
    _ = ∫ y, ∫ x, F y x ∂μ ∂μ :=
      (integral_integral_swap (hc.integrable_of_hasCompactSupport hs)).symm
    _ = ∫ y, ∫ z, f y * g z * w (y * z) ∂μ ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simpa only [F, inv_mul_cancel_left] using (integral_mul_left_eq_self (F y) y).symm

theorem integral_compactlySupportedMulConvolution (f g : C_c(G, 𝕜)) :
    ∫ x, compactlySupportedMulConvolution μ f g x ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  simpa only [mul_one, integral_const_mul, integral_mul_const] using
    (integral_compactlySupportedMulConvolution_mul μ f g (w := fun _ => 1) continuous_const)

end Langlands.Analysis
