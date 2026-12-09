import Langlands.Analysis.NonnegativeConvolution

/-! # Moments of convolution powers against a spherical weight -/

noncomputable section

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

variable {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)

/-- The convolution power with `n + 1` copies of a nonnegative density. -/
def nonnegativeConvolutionIterate (f : G → ℝ≥0∞) : ℕ → G → ℝ≥0∞
  | 0 => f
  | n + 1 => nonnegativeConvolution μ f (nonnegativeConvolutionIterate f n)

section

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [Measure.IsMulLeftInvariant μ]

omit [Measure.IsMulLeftInvariant μ] in
theorem measurable_nonnegativeConvolutionIterate {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∀ n, Measurable (nonnegativeConvolutionIterate μ f n)
  | 0 => hf
  | n + 1 => measurable_nonnegativeConvolution μ hf
      (measurable_nonnegativeConvolutionIterate hf n)

theorem nonnegativeConvolutionIterate_add {f : G → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    ∀ n, nonnegativeConvolution μ (nonnegativeConvolutionIterate μ f n)
      (nonnegativeConvolutionIterate μ f m) = nonnegativeConvolutionIterate μ f (n + m + 1)
  | 0 => by simp [nonnegativeConvolutionIterate]
  | n + 1 => by
      have hindex : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
      rw [hindex]
      change nonnegativeConvolution μ (nonnegativeConvolution μ f
        (nonnegativeConvolutionIterate μ f n)) (nonnegativeConvolutionIterate μ f m) =
          nonnegativeConvolution μ f (nonnegativeConvolutionIterate μ f (n + m + 1))
      rw [nonnegativeConvolution_assoc μ hf (measurable_nonnegativeConvolutionIterate μ hf n)
        (measurable_nonnegativeConvolutionIterate μ hf m), nonnegativeConvolutionIterate_add hf m n]

private theorem nonnegativeConvolutionIterate_inv {f : G → ℝ≥0∞} (hf : Measurable f)
    (hs : ∀ x, f x⁻¹ = f x) :
    ∀ n x, nonnegativeConvolutionIterate μ f n x⁻¹ = nonnegativeConvolutionIterate μ f n x
  | 0, x => hs x
  | n + 1, x => by
      change nonnegativeConvolution μ f (nonnegativeConvolutionIterate μ f n) x⁻¹ = _
      rw [nonnegativeConvolution_inv μ, funext (nonnegativeConvolutionIterate_inv hf hs n),
        funext hs]
      change nonnegativeConvolution μ (nonnegativeConvolutionIterate μ f n)
        (nonnegativeConvolutionIterate μ f 0) x = _
      rw [nonnegativeConvolutionIterate_add μ hf]

theorem lintegral_nonnegativeConvolutionIterate {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∀ n, (∫⁻ x, nonnegativeConvolutionIterate μ f n x ∂μ) = (∫⁻ x, f x ∂μ) ^ (n + 1)
  | 0 => by simp [nonnegativeConvolutionIterate]
  | n + 1 => by
      rw [nonnegativeConvolutionIterate, nonnegativeConvolution_mass μ hf
        (measurable_nonnegativeConvolutionIterate μ hf n), lintegral_nonnegativeConvolutionIterate hf n]
      exact (pow_succ' _ (n + 1)).symm

end

variable {K : Subgroup G} (ν : Measure K)

/-- The product formula for a weight under averaging over a subgroup. -/
def HasSphericalProductFormula (w : G → ℝ≥0∞) : Prop :=
  ∀ x y, (∫⁻ k : K, w (x * (k : G) * y) ∂ν) = w x * w y

section

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [Measure.IsMulLeftInvariant μ]
  [IsProbabilityMeasure ν]

theorem nonnegativeConvolution_spherical {f g w : G → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hw : Measurable w)
    (hgK : ∀ (k : K) y, g ((k : G) * y) = g y)
    (hprod : HasSphericalProductFormula ν w) :
    (∫⁻ z, nonnegativeConvolution μ f g z * w z ∂μ) =
      (∫⁻ x, f x * w x ∂μ) * (∫⁻ y, g y * w y ∂μ) := by
  have hfw : Measurable (fun x => f x * w x) := hf.mul hw
  have hgw : Measurable (fun x => g x * w x) := hg.mul hw
  rw [nonnegativeConvolutionIntegral μ f g w hf hg hw, ← lintegral_mul_const _ hfw]
  refine lintegral_congr fun x => ?_
  rw [mul_assoc]
  congr 1
  have htrans (k : K) :
      (∫⁻ y, g y * w (x * (k : G) * y) ∂μ) = ∫⁻ y, g y * w (x * y) ∂μ := by
    simpa only [hgK, mul_assoc] using
      lintegral_mul_left_eq_self (fun y => g y * w (x * y)) (μ := μ) (k : G)
  calc
    _ = ∫⁻ k : K, ∫⁻ y, g y * w (x * (k : G) * y) ∂μ ∂ν := by simp_rw [htrans]; simp
    _ = ∫⁻ y, ∫⁻ k : K, g y * w (x * (k : G) * y) ∂ν ∂μ :=
      lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
      rw [← lintegral_const_mul _ hgw]
      refine lintegral_congr fun y => ?_
      have hky : Measurable (fun k : K => w (x * (k : G) * y)) := by fun_prop
      rw [lintegral_const_mul _ hky, hprod x y, mul_left_comm]

private theorem lintegral_nonnegativeConvolutionIterate_spherical {f w : G → ℝ≥0∞}
    (hf : Measurable f) (hw : Measurable w) (hfK : ∀ (k : K) y, f ((k : G) * y) = f y)
    (hprod : HasSphericalProductFormula ν w) :
    ∀ n, (∫⁻ x, nonnegativeConvolutionIterate μ f n x * w x ∂μ) = (∫⁻ x, f x * w x ∂μ) ^ (n + 1)
  | 0 => by simp [nonnegativeConvolutionIterate]
  | n + 1 => by
      have hK (k : K) (y : G) :
          nonnegativeConvolutionIterate μ f n ((k : G) * y) = nonnegativeConvolutionIterate μ f n y := by
        cases n with
        | zero => exact hfK k y
        | succ n => exact nonnegativeConvolution_leftInvariant μ (hfK k) y
      rw [nonnegativeConvolutionIterate, nonnegativeConvolution_spherical μ ν hf
        (measurable_nonnegativeConvolutionIterate μ hf n) hw hK hprod,
        lintegral_nonnegativeConvolutionIterate_spherical hf hw hfK hprod n]
      exact (pow_succ' _ (n + 1)).symm

end

/-- A bound for the square integral of convolution powers with at least two factors.
The base is the weighted moment of the density, where the weight is spherical. -/
def NonnegativeConvolutionPowerMomentsStatement [MeasurableMul₂ G] [MeasurableInv G]
    [SFinite μ] [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure ν] : Prop :=
  ∀ (f w : G → ℝ≥0∞), Measurable f → Measurable w →
    (∀ x, f x⁻¹ = f x) → (∀ (k : K) x, f ((k : G) * x) = f x) →
    HasSphericalProductFormula ν w →
    ∀ C : ℝ≥0∞, (∀ x, nonnegativeConvolution μ f f x ≤ C * w x) →
      ∀ n : ℕ, (∫⁻ x, nonnegativeConvolutionIterate μ f (n + 1) x ^ (2 : ℕ) ∂μ) ≤
        C * (∫⁻ x, f x * w x ∂μ) ^ (n + n + 2)

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [Measure.IsMulLeftInvariant μ]
  [IsProbabilityMeasure ν]

theorem nonnegativeConvolutionPowerMoments : NonnegativeConvolutionPowerMomentsStatement μ ν := by
  intro f w hf hw hs hfK hprod C hC n
  let d := nonnegativeConvolutionIterate μ f
  have hinv := nonnegativeConvolutionIterate_inv μ hf hs
  calc
    _ = nonnegativeConvolution μ (d (n + 1)) (d (n + 1)) 1 := by
      simp only [d, nonnegativeConvolution, MeasureTheory.mlconvolution, mul_one, hinv, pow_two]
    _ = nonnegativeConvolution μ (nonnegativeConvolution μ f f) (d (n + n + 1)) 1 := by
      change nonnegativeConvolution μ (d (n + 1)) (d (n + 1)) 1 =
        nonnegativeConvolution μ (d 1) (d (n + n + 1)) 1
      dsimp only [d]
      rw [nonnegativeConvolutionIterate_add μ hf, nonnegativeConvolutionIterate_add μ hf]
      congr 2
      omega
    _ ≤ ∫⁻ x, C * (d (n + n + 1) x * w x) ∂μ := by
      refine lintegral_mono fun x => ?_
      simp only [d, mul_one, hinv]
      simpa only [mul_assoc, mul_comm (w x)] using
        mul_le_mul' (hC x) (le_refl (d (n + n + 1) x))
    _ = _ := by
      have hmeas : Measurable (fun x => d (n + n + 1) x * w x) :=
        (measurable_nonnegativeConvolutionIterate μ hf _).mul hw
      rw [lintegral_const_mul _ hmeas]
      exact congrArg (C * ·) (lintegral_nonnegativeConvolutionIterate_spherical μ ν hf hw hfK hprod _)

end Langlands.Analysis
