import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Langlands.Stabilization.Local.ChamberCutoff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Chamber inversion on real height spaces (MW IX.5.8) -/

noncomputable section
open MeasureTheory Langlands.GMFamily
open scoped RealInnerProductSpace ContDiff SchwartzMap

namespace Langlands.Stabilization.Local.Archimedean

open WeightedReal

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

/-- The integral over `ν + i A*`. The spectral function is written as `J ν t` at
`ν + 2πi t` in inner product coordinates. -/
def shiftedHeight (J : A → A → ℂ) (ν X : A) : ℂ :=
  Complex.exp (-↑⟪ν, X⟫) * heightCoefficient (J ν) X

/-- Holomorphic dependence in `L¹` along the complex line from `ν` to `μ`.
The equality of representatives is only required almost everywhere on each translate. -/
def AnalyticShift (J : A → A → ℂ) (ν μ : A) : Prop :=
  ∃ (U : Set ℂ) (F : ℂ → Lp ℂ 1 (volume : Measure A)), IsOpen U ∧ IsPreconnected U ∧
    0 ∈ U ∧ 1 ∈ U ∧ AnalyticOnNhd ℂ F U ∧ ∀ z ∈ U,
      (F z : A → ℂ) =ᵐ[volume] fun t => J (ν + z.re • (μ - ν))
        (t + (z.im / (2 * Real.pi)) • (μ - ν))

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E}

/-- A translate of the open dual chamber, with threshold `b` on the restricted roots
representing positive coroot rays. -/
def Deep (P : parabolics R a) (b : ℝ) (ν : a) : Prop :=
  ∀ r ∈ P.val, b < ⟪r, (ν : E)⟫

variable [MeasurableSpace a] [BorelSpace a]

/-- Analytic hypotheses on a rational weighted character in one deep chamber. -/
structure ChamberEstimates (J : a → a → ℂ) (P : parabolics R a) (b : ℝ) : Prop where
  shift : ∀ ν μ, Deep P b ν → Deep P b μ → AnalyticShift J ν μ
  rapid : ∀ ν, Deep P b ν → ∃ f : 𝓢(↥a, ℂ), J ν =ᵐ[volume] ⇑f
  growth : ∀ ν, Deep P b ν → ∃ B : ℝ, ∀ d : a, Chamber.Positive P d →
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      (∫ t, ‖J (ν + s • d) t‖) ≤ C * Real.exp (s * (B * ‖d‖))

/-- The height integrand in the definition of the compact rational character. -/
def chamberTransform (w : parabolics R a → a → ℝ) (ν : parabolics R a → a)
    (J : a → a → ℂ) (X : a) : ℂ :=
  ∑ P, (w P X : ℂ) * shiftedHeight J (ν P) X

/-- Outer integral in the definition of `ᶜJ^{rat,G̃}_M̃`. -/
def compactTransform (w : parabolics R a → a → ℝ) (ν : parabolics R a → a)
    (J : a → a → ℂ) : ℂ := ∫ X, chamberTransform w ν J X

/-- Shift independence and the smooth compact support assertion in MW IX.5.8 (i). -/
def ChamberTransformStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace a] [BorelSpace a]
    (w : parabolics R a → a → ℝ) (b : parabolics R a → ℝ) (J : a → a → ℂ),
    Chamber.IsPartition w → (∀ P, ContDiff ℝ ∞ (w P)) →
    (∀ P, ChamberEstimates J P (b P)) →
    ∀ ν : parabolics R a → a, (∀ P, Deep P (b P) (ν P)) →
      ContDiff ℝ ∞ (chamberTransform w ν J) ∧ HasCompactSupport (chamberTransform w ν J) ∧
      Integrable (chamberTransform w ν J) ∧
      ∀ μ : parabolics R a → a, (∀ P, Deep P (b P) (μ P)) →
        (∀ P, shiftedHeight J (ν P) = shiftedHeight J (μ P)) ∧
        chamberTransform w ν J = chamberTransform w μ J ∧
        compactTransform w ν J = compactTransform w μ J

end Langlands.Stabilization.Local.Archimedean
