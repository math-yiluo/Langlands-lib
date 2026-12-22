import Langlands.Stabilization.Local.WeightedCharacters.CompactSpectral
import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Langlands.HarmonicAnalysis.TorusFourierDecay
import Mathlib.MeasureTheory.Integral.Prod

/-! # Restriction of the contour to induced twists -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open MeasureTheory Langlands.HarmonicAnalysis.TorusFourier
open scoped FourierTransform RealInnerProductSpace

universe u v w x

namespace FibreFourier

variable {Ω : Type u} [MeasurableSpace Ω] {T : Type w} [MeasurableSpace T] {Y : Type x}

/-- The full Fourier coefficient at a point of the fibre in product coordinates.
`e` includes the shift on the inducing contour, and `χ` is the transverse phase. -/
def full (μ : Measure Ω) (e : Ω → ℂ) (ν : Measure T) (χ : Y → T → ℂ)
    (F : Ω × T → ℂ) (z : Y) : ℂ :=
  ∫ p, χ z p.2 * (Complex.exp (-e p.1) * F p) ∂μ.prod ν

/-- Partial Fourier coefficient along the inducing twists. -/
def partialCoeff (μ : Measure Ω) (e : Ω → ℂ) (F : Ω × T → ℂ) (t : T) : ℂ :=
  contourCoefficient μ e (fun u => F (u, t))

/-- For a weighted sum of restrictions to the transverse identity `a`, the
coefficient is the sum of the full coefficients integrated over the fibre.
`P` prescribes the regularity needed for inversion on the transverse group. -/
def Restriction {Λ : Type v} [Fintype Λ] (c : Λ → ℝ) (μ : Measure Ω) (e : Ω → ℂ)
    [MeasurableSpace Y] (a : T) (ν : Measure T) (χ : Y → T → ℂ) (ρ : Measure Y)
    (P : (T → ℂ) → Prop) : Prop :=
  ∀ (F : Λ → Ω × T → ℂ) (J : Ω → ℂ),
    (∀ l, c l ≠ 0 →
      Integrable (fun p => Complex.exp (-e p.1) * F l p) (μ.prod ν) ∧
      Integrable (fun u => Complex.exp (-e u) * F l (u, a)) μ ∧
      P (partialCoeff μ e (F l)) ∧ Integrable (full μ e ν χ (F l)) ρ) →
    (∀ u, J u = ∑ l, (c l : ℂ) * F l (u, a)) →
    Integrable (fun u => Complex.exp (-e u) * J u) μ ∧
    contourCoefficient μ e J = ∑ l, (c l : ℂ) * ∫ z, full μ e ν χ (F l) z ∂ρ

end FibreFourier

/-- Mœglin–Waldspurger X.4.2, pp. 1184–1185. The non-invariant descent
formula after taking Fourier coefficients, for real and lattice fibres. -/
def FibreFourierStatement : Prop :=
  ∀ {Λ : Type v} [Fintype Λ] (c : Λ → ℝ) {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (e : Ω → ℂ),
    (∀ {B : Type w} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
        [MeasurableSpace B] [BorelSpace B],
      FibreFourier.Restriction c μ e (0 : B) volume (fun (z t : B) => (𝐞 (-⟪t, z⟫) : ℂ))
        volume (fun G => ContinuousAt G 0)) ∧
    ∀ {I : Type x} [Fintype I] (ν : Measure (I → Circle)) [IsProbabilityMeasure ν]
      [ν.IsMulLeftInvariant],
      FibreFourier.Restriction c μ e 1 ν torusCharacter Measure.count Continuous

end Langlands.Stabilization.Local.WeightedCharacters
