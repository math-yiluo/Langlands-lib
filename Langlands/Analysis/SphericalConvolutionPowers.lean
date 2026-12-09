import Langlands.Analysis.CompactlySupportedMulConvolution
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Order.Compact

/-! # Convolution powers of a nonnegative test function and a spherical weight -/

noncomputable section

open Function MeasureTheory Set
open scoped CompactlySupported

set_option autoImplicit false

namespace Langlands.Analysis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- The sequence beginning at the first positive convolution power. -/
def compactlySupportedMulConvolutionPowers {𝕜 : Type*} [RCLike 𝕜] (f : C_c(G, 𝕜)) :
    ℕ → C_c(G, 𝕜)
  | 0 => f
  | n + 1 => compactlySupportedMulConvolution μ f (compactlySupportedMulConvolutionPowers f n)

variable {K : Subgroup G} [MeasurableSpace K]

/-- Spherical product identity relative to a measure on the compact subgroup. -/
def HasSphericalProduct (ν : Measure K) (φ : G → ℝ) : Prop :=
  ∀ x y, ∫ k, φ (x * (k : G) * y) ∂ν = φ x * φ y

variable [CompactSpace K] [BorelSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {φ : G → ℝ}
  (hφ : Continuous φ) (hprod : HasSphericalProduct ν φ)

section Average

include hφ hprod in
omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem integral_mul_spherical_mul_right [μ.IsMulRightInvariant] (f : C_c(G, ℝ))
    (hf : ∀ (k : K) x, f (x * (k : G)) = f x) (x : G) :
    ∫ y, f y * φ (y * x) ∂μ = (∫ y, f y * φ y ∂μ) * φ x := by
  let F (y : G) (k : K) := f y * φ (y * (k : G) * x)
  have hF : Continuous (uncurry F) :=
    (f.continuous.comp continuous_fst).mul
      (hφ.comp ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul
        continuous_const))
  have hFs : HasCompactSupport (uncurry F) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.prod isCompact_univ) ?_
    exact fun p hp => ⟨subset_tsupport f (left_ne_zero_of_mul hp), mem_univ _⟩
  have hchange (k : K) : ∫ y, F y k ∂μ = ∫ y, f y * φ (y * x) ∂μ := by
    simpa only [F, hf k] using (integral_mul_right_eq_self (μ := μ)
      (fun y => f y * φ (y * x)) (k : G))
  calc
    _ = ∫ k, ∫ y, F y k ∂μ ∂ν := by simp_rw [hchange]; simp
    _ = ∫ y, ∫ k, F y k ∂ν ∂μ := (integral_integral_swap_of_hasCompactSupport hF hFs).symm
    _ = ∫ y, (f y * φ y) * φ x ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      change (∫ k, f y * φ (y * (k : G) * x) ∂ν) = _
      rw [integral_const_mul, hprod y x, mul_assoc]
    _ = _ := integral_mul_const _ _

include hφ hprod in
omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem integral_mul_spherical_inv_mul [μ.IsMulLeftInvariant] (f : C_c(G, ℝ))
    (hf : ∀ (k : K) x, f ((k : G) * x) = f x)
    (hinv : ∀ x, φ x⁻¹ = φ x) (x : G) :
    ∫ y, f y * φ (y⁻¹ * x) ∂μ = (∫ y, f y * φ y ∂μ) * φ x := by
  let F (y : G) (k : K) := f y * φ (y⁻¹ * (k : G) * x)
  have hF : Continuous (uncurry F) :=
    (f.continuous.comp continuous_fst).mul
      (hφ.comp ((continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul
        continuous_const))
  have hFs : HasCompactSupport (uncurry F) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.prod isCompact_univ) ?_
    exact fun p hp => ⟨subset_tsupport f (left_ne_zero_of_mul hp), mem_univ _⟩
  have hchange (k : K) : ∫ y, F y k ∂μ = ∫ y, f y * φ (y⁻¹ * x) ∂μ := by
    simpa only [F, ← Subgroup.coe_inv, hf k⁻¹, mul_inv_rev, inv_inv] using
      (integral_mul_left_eq_self (μ := μ) (fun y => f y * φ (y⁻¹ * x)) ((k⁻¹ : K) : G))
  calc
    _ = ∫ k, ∫ y, F y k ∂μ ∂ν := by simp_rw [hchange]; simp
    _ = ∫ y, ∫ k, F y k ∂ν ∂μ := (integral_integral_swap_of_hasCompactSupport hF hFs).symm
    _ = ∫ y, (f y * φ y) * φ x ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      change (∫ k, f y * φ (y⁻¹ * (k : G) * x) ∂ν) = _
      rw [integral_const_mul, hprod y⁻¹ x, hinv, mul_assoc]
    _ = _ := integral_mul_const _ _

end Average

variable [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

include hφ hprod in
theorem integral_compactlySupportedMulConvolution_mul_spherical (f g : C_c(G, ℝ))
    (hf : ∀ (k : K) x, f (x * (k : G)) = f x) :
    ∫ x, compactlySupportedMulConvolution μ f g x * φ x ∂μ =
      (∫ x, f x * φ x ∂μ) * ∫ x, g x * φ x ∂μ := by
  let F (y z : G) := f y * g z * φ (y * z)
  have hF : Continuous (uncurry F) :=
    ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).mul
      (hφ.comp (continuous_fst.mul continuous_snd))
  have hFs : HasCompactSupport (uncurry F) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.prod g.hasCompactSupport) ?_
    exact fun p hp => ⟨subset_tsupport f (left_ne_zero_of_mul (left_ne_zero_of_mul hp)),
      subset_tsupport g (right_ne_zero_of_mul (left_ne_zero_of_mul hp))⟩
  calc
    _ = ∫ y, ∫ z, F y z ∂μ ∂μ := integral_compactlySupportedMulConvolution_mul μ f g hφ
    _ = ∫ z, ∫ y, F y z ∂μ ∂μ := integral_integral_swap_of_hasCompactSupport hF hFs
    _ = _ := by
      simp_rw [F, mul_right_comm (f _), integral_mul_const,
        integral_mul_spherical_mul_right μ hφ hprod f hf, mul_assoc, integral_const_mul]
      apply congrArg ((∫ y, f y * φ y ∂μ) * ·)
      exact integral_congr_ae (ae_of_all _ fun z => mul_comm (φ z) (g z))

omit [μ.IsMulRightInvariant] in
theorem integral_compactlySupportedMulConvolutionPowers (f : C_c(G, ℝ)) (n : ℕ) :
    ∫ x, compactlySupportedMulConvolutionPowers μ f n x ∂μ =
      (∫ x, f x ∂μ) ^ (n + 1) := by
  induction n with
  | zero => simp [compactlySupportedMulConvolutionPowers]
  | succ n ih =>
    rw [compactlySupportedMulConvolutionPowers, integral_compactlySupportedMulConvolution, ih]
    exact (pow_succ' _ _).symm

include hφ hprod in
theorem integral_compactlySupportedMulConvolutionPowers_mul_spherical (f : C_c(G, ℝ))
    (hf : ∀ (k : K) x, f (x * (k : G)) = f x) (n : ℕ) :
    ∫ x, compactlySupportedMulConvolutionPowers μ f n x * φ x ∂μ =
      (∫ x, f x * φ x ∂μ) ^ (n + 1) := by
  induction n with
  | zero => simp [compactlySupportedMulConvolutionPowers]
  | succ n ih =>
    rw [compactlySupportedMulConvolutionPowers,
      integral_compactlySupportedMulConvolution_mul_spherical μ hφ hprod f _ hf, ih]
    exact (pow_succ' _ _).symm

omit [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem nonneg_compactlySupportedMulConvolutionPowers (f : C_c(G, ℝ))
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : G) :
    0 ≤ compactlySupportedMulConvolutionPowers μ f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact compactlySupportedMulConvolution_nonneg μ _ _ hf ih x

include hφ hprod in
omit [SigmaFinite μ] [μ.IsMulRightInvariant] in
theorem exists_mul_spherical_bound_convolutionPowers (f : C_c(G, ℝ))
    (hf : ∀ x, 0 ≤ f x) (hleft : ∀ (k : K) x, f ((k : G) * x) = f x)
    (hpos : ∀ x, 0 < φ x) (hinv : ∀ x, φ x⁻¹ = φ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : G),
      compactlySupportedMulConvolutionPowers μ f n x ≤
        C * (∫ y, f y * φ y ∂μ) ^ n * φ x := by
  let c := ∫ y, f y * φ y ∂μ
  have hc : 0 ≤ c := integral_nonneg fun y => mul_nonneg (hf y) (hpos y).le
  have hdiv : Continuous (fun x => f x / φ x) :=
    f.continuous.div hφ fun x => (hpos x).ne'
  obtain ⟨M, hM⟩ := f.hasCompactSupport.bddAbove_image hdiv.continuousOn
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC, fun n => ?_⟩
  induction n with
  | zero =>
    intro x
    simp only [compactlySupportedMulConvolutionPowers, pow_zero, mul_one]
    by_cases hx : x ∈ tsupport f
    · exact (div_le_iff₀ (hpos x)).mp ((hM ⟨x, hx, rfl⟩).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact mul_nonneg hC (hpos x).le
  | succ n ih =>
    intro x
    rw [compactlySupportedMulConvolutionPowers, compactlySupportedMulConvolution_apply]
    let g := compactlySupportedMulConvolutionPowers μ f n
    have hcont : Continuous (fun y => C * c ^ n * φ y) := continuous_const.mul hφ
    calc
      _ ≤ ∫ y, f y * (C * c ^ n * φ (y⁻¹ * x)) ∂μ := by
        refine integral_mono
          (integrable_compactlySupportedMulConvolution_integrand μ f g.continuous x)
          (integrable_compactlySupportedMulConvolution_integrand μ f hcont x) fun y => ?_
        exact mul_le_mul_of_nonneg_left (ih (y⁻¹ * x)) (hf y)
      _ = (C * c ^ n) * ∫ y, f y * φ (y⁻¹ * x) ∂μ := by
        simp_rw [mul_left_comm (f _), integral_const_mul]
      _ = _ := by
        rw [integral_mul_spherical_inv_mul μ hφ hprod f hleft hinv, ← mul_assoc]
        change C * c ^ n * c * φ x = C * c ^ (n + 1) * φ x
        rw [pow_succ, mul_assoc C]

include hφ hprod in
theorem exists_integral_sq_convolutionPowers_le (f : C_c(G, ℝ))
    (hf : ∀ x, 0 ≤ f x) (hleft : ∀ (k : K) x, f ((k : G) * x) = f x)
    (hright : ∀ (k : K) x, f (x * (k : G)) = f x)
    (hpos : ∀ x, 0 < φ x) (hinv : ∀ x, φ x⁻¹ = φ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ x, compactlySupportedMulConvolutionPowers μ f n x ^ 2 ∂μ) ≤
        C * (∫ x, f x * φ x ∂μ) ^ (2 * n + 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_mul_spherical_bound_convolutionPowers
    μ hφ hprod f hf hleft hpos hinv
  let c := ∫ x, f x * φ x ∂μ
  refine ⟨C, hC, fun n => ?_⟩
  let g := compactlySupportedMulConvolutionPowers μ f n
  have hleftint : Integrable (fun x => g x ^ 2) μ := by
    simp only [pow_two]
    exact (g.continuous.mul g.continuous).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_left
  have hrightint : Integrable (fun x => C * c ^ n * (g x * φ x)) μ :=
    ((g.continuous.mul hφ).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right).const_mul _
  calc
    _ ≤ ∫ x, C * c ^ n * (g x * φ x) ∂μ := by
      refine integral_mono hleftint hrightint fun x => ?_
      rw [pow_two, mul_left_comm (C * c ^ n)]
      exact mul_le_mul_of_nonneg_left (hbound n x)
        (nonneg_compactlySupportedMulConvolutionPowers μ f hf n x)
    _ = _ := by
      rw [integral_const_mul,
        integral_compactlySupportedMulConvolutionPowers_mul_spherical μ hφ hprod f hright n]
      change C * c ^ n * c ^ (n + 1) = C * c ^ (2 * n + 1)
      rw [mul_assoc, ← pow_add, two_mul, Nat.add_assoc]

end Langlands.Analysis
