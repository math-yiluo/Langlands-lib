import Langlands.Representation.RealReductive.ZeroGroupMixedSmoothing

/-! # Bounds for the two-sided smoothing integral -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "ι" => R.zeroGroupToAlgebra

private theorem integrable_kernel_mul {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ] {κ f : H → ℝ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) (hf : Continuous f) :
    Integrable (fun y => κ y * f y) μ := by
  have hc := hκc.mul_right (f' := f)
  exact (hκ.mul hf).integrable_of_hasCompactSupport hc

/-- The absolute mass of the restriction of an ambient kernel to the norm-one group. -/
def zeroGroupKernelAbsMass (μ : Measure R.zeroGroup) (φ : A → ℝ) : ℝ :=
  ∫ y, ‖φ (ι y)‖ ∂μ

theorem zeroGroupKernelAbsMass_nonneg (μ : Measure R.zeroGroup) (φ : A → ℝ) :
    0 ≤ R.zeroGroupKernelAbsMass μ φ :=
  integral_nonneg fun _ => norm_nonneg _

variable (μ : Measure R.zeroGroup) [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  [IsFiniteMeasureOnCompacts μ]

/-- The norm of two-sided convolution is bounded by the product of the two kernel
masses in absolute value times a bound for the input on the sampled set. -/
theorem norm_twoSidedKernelSmoothing_le {φ ψ : A → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) {S T : Set R.zeroGroup}
    (hS : IsCompact S) (hT : IsCompact T)
    (hφs : ∀ y ∉ S, φ (ι y) = 0) (hψs : ∀ z ∉ T, ψ (ι z) = 0)
    {f : R.zeroGroup → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (g : R.zeroGroup) {b : ℝ} (hb : ∀ y ∈ S, ∀ z ∈ T, ‖f (y⁻¹ * g * z)‖ ≤ b) :
    ‖R.twoSidedKernelSmoothing μ φ ψ f g‖ ≤
      R.zeroGroupKernelAbsMass μ φ * (R.zeroGroupKernelAbsMass μ ψ * b) := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let F (y : R.zeroGroup) := R.rightKernelSmoothing μ ψ f (y⁻¹ * g)
  have hψn : HasCompactSupport (fun z => ‖ψ (ι z)‖) :=
    HasCompactSupport.intro hT fun z hz => by simp [hψs z hz]
  have hφn : HasCompactSupport (fun y => ‖φ (ι y)‖) :=
    HasCompactSupport.intro hS fun y hy => by simp [hφs y hy]
  have hψcont : Continuous (fun z => ‖ψ (ι z)‖) := (hψ.continuous.comp R.continuous_zeroGroupToAlgebra).norm
  have hφcont : Continuous (fun y => ‖φ (ι y)‖) := (hφ.continuous.comp R.continuous_zeroGroupToAlgebra).norm
  have hF : Continuous F := (R.continuous_rightKernelSmoothing μ hψ hf hfc).comp
    (continuous_inv.mul continuous_const)
  have hInner {y : R.zeroGroup} (hy : y ∈ S) : ‖F y‖ ≤ (∫ z, ‖ψ (ι z)‖ ∂μ) * b := by
    change ‖R.rightKernelSmoothing μ ψ f (y⁻¹ * g)‖ ≤ _
    rw [R.rightKernelSmoothing_eq_integral, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all μ fun _ => norm_nonneg _)
      ((hψcont.integrable_of_hasCompactSupport hψn).mul_const b) ?_)
    exact ae_of_all μ fun z => by
      by_cases hz : z ∈ T
      · simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hb y hy z hz) (norm_nonneg (ψ (ι z)))
      · simp [hψs z hz]
  change ‖R.leftKernelSmoothing μ φ (R.rightKernelSmoothing μ ψ f) g‖ ≤ _
  rw [R.leftKernelSmoothing_eq_integral, zeroGroupKernelAbsMass, ← integral_mul_const]
  refine (norm_integral_le_integral_norm (fun y => φ (ι y) * F y)).trans ?_
  simp_rw [norm_mul]
  refine integral_mono (integrable_kernel_mul μ hφcont hφn hF.norm)
    ((hφcont.integrable_of_hasCompactSupport hφn).mul_const _) fun y => ?_
  by_cases hy : y ∈ S
  · exact mul_le_mul_of_nonneg_left (hInner hy) (norm_nonneg _)
  · simp [hφs y hy]

/-- With nonnegative kernels, pointwise order of the input on the sampled set is
preserved by convolution. Constant inputs are allowed on either side. -/
theorem twoSidedKernelSmoothing_le_of_sample_le {φ ψ : A → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) {S T : Set R.zeroGroup}
    (hS : IsCompact S) (hT : IsCompact T)
    (hφs : ∀ y ∉ S, φ (ι y) = 0) (hψs : ∀ z ∉ T, ψ (ι z) = 0)
    (hφ0 : ∀ a, 0 ≤ φ a) (hψ0 : ∀ a, 0 ≤ ψ a)
    {f₁ f₂ : R.zeroGroup → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hfc₁ : HasCompactSupport f₁ ∨ ∃ b, f₁ = fun _ => b)
    (hfc₂ : HasCompactSupport f₂ ∨ ∃ b, f₂ = fun _ => b)
    (g : R.zeroGroup) (hb : ∀ y ∈ S, ∀ z ∈ T, f₁ (y⁻¹ * g * z) ≤ f₂ (y⁻¹ * g * z)) :
    R.twoSidedKernelSmoothing μ φ ψ f₁ g ≤ R.twoSidedKernelSmoothing μ φ ψ f₂ g := by
  let := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  have hφc : HasCompactSupport (φ ∘ ι) := HasCompactSupport.intro hS hφs
  have hψc : HasCompactSupport (ψ ∘ ι) := HasCompactSupport.intro hT hψs
  have hφb : Continuous (φ ∘ ι) := hφ.continuous.comp R.continuous_zeroGroupToAlgebra
  have hψb : Continuous (ψ ∘ ι) := hψ.continuous.comp R.continuous_zeroGroupToAlgebra
  have hC {f : R.zeroGroup → ℝ} (hf : Continuous f)
      (hfc : HasCompactSupport f ∨ ∃ b, f = fun _ => b) :
      Continuous (fun y => R.rightKernelSmoothing μ ψ f (y⁻¹ * g)) := by
    rcases hfc with hfc | ⟨b, rfl⟩
    · exact (R.continuous_rightKernelSmoothing μ hψ hf hfc).comp (continuous_inv.mul continuous_const)
    · simpa only [R.rightKernelSmoothing_eq_integral] using
        (continuous_const : Continuous (fun _ : R.zeroGroup => ∫ z, ψ (ι z) * b ∂μ))
  change R.leftKernelSmoothing μ φ (R.rightKernelSmoothing μ ψ f₁) g ≤
    R.leftKernelSmoothing μ φ (R.rightKernelSmoothing μ ψ f₂) g
  rw [R.leftKernelSmoothing_eq_integral, R.leftKernelSmoothing_eq_integral]
  refine integral_mono (integrable_kernel_mul μ hφb hφc (hC hf₁ hfc₁))
    (integrable_kernel_mul μ hφb hφc (hC hf₂ hfc₂)) fun y => ?_
  by_cases hy : y ∈ S
  · apply mul_le_mul_of_nonneg_left _ (hφ0 (ι y))
    simp only [R.rightKernelSmoothing_eq_integral]
    have hC' (f : R.zeroGroup → ℝ) (hf : Continuous f) : Continuous (fun z => f (y⁻¹ * g * z)) :=
      hf.comp (continuous_const.mul continuous_id)
    refine integral_mono (integrable_kernel_mul μ hψb hψc (hC' f₁ hf₁))
      (integrable_kernel_mul μ hψb hψc (hC' f₂ hf₂)) fun z => ?_
    by_cases hz : z ∈ T
    · exact mul_le_mul_of_nonneg_left (hb y hy z hz) (hψ0 (ι z))
    · simp [hψs z hz]
  · simp [hφs y hy]

omit [IsFiniteMeasureOnCompacts μ] in
theorem twoSidedKernelSmoothing_const (φ ψ : A → ℝ) (b : ℝ) (g : R.zeroGroup) :
    R.twoSidedKernelSmoothing μ φ ψ (fun _ => b) g =
      (∫ y, φ (ι y) ∂μ) * ((∫ z, ψ (ι z) ∂μ) * b) := by
  rw [R.twoSidedKernelSmoothing_eq_integral]
  simp only [integral_mul_const]

end Langlands.RealReductive.RealReductiveGroup
