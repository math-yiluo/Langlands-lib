import Langlands.Stabilization.Local.Archimedean.GammaOneSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # The spherical Fourier kernel for the real split rank-one correction -/

noncomputable section
open MeasureTheory
open scoped FourierTransform SchwartzMap Real
namespace Langlands.Stabilization.Local.SL2Real
open Langlands.Stabilization.Local.Archimedean

/-- Coroot parameter for the self-dual measure in the height coordinate. -/
def axis (t : ℝ) : ℂ := (2 * π * t : ℝ) * Complex.I

/-- Even kernel on the height line. -/
def kernel (x : ℝ) : ℂ := ↑(1 / (2 * (1 + Real.exp |x|)) : ℝ)

/-- Spherical weighted trace in the two-chamber normalization with positive
coroot of length one. The input is the height profile of the ordinary trace. -/
def weightedTrace (h : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ := -gammaOneReg (axis t) * (𝓕⁻ h) t

/-- The forward Fourier transform uses the negative phase. -/
def KernelStatement : Prop :=
  GammaOneSeriesStatement →
  Integrable kernel ∧ (∀ t, 𝓕 kernel t = gammaOneReg (axis t)) ∧
  ∀ h : 𝓢(ℝ, ℂ), Integrable (weightedTrace h) ∧
    ∀ H : ℝ, 𝓕 (weightedTrace h) H = -(∫ x : ℝ, kernel x * h (H + x))

end Langlands.Stabilization.Local.SL2Real
