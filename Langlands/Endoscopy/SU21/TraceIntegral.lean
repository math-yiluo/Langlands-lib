import Langlands.Endoscopy.SU21.Bruhat
import Langlands.Endoscopy.SU21.TraceMeasure
import Langlands.Endoscopy.TateRecovery
import Mathlib.Analysis.Analytic.Basic

/-! # The skew-line integral of AGIKMS, Lemma 2.7.2 -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root

namespace Langlands.Endoscopy.SU21

universe u v
variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- The function integrated against additive Haar measure on `E₀`. -/
def lineIntegrand (χ : Quasicharacter E) (s : ℂ) (y : TraceZero F E) : ℂ :=
  (χ (shiftUnit y) : ℂ) * TateRecovery.absPower (shiftUnit y) (s - 1)

variable [MeasurableSpace E]

/-- `A(s,χ)` with the line measure explicit. -/
def lineIntegral (dy : AdditiveHaarMeasure (TraceZero F E)) (χ : Quasicharacter E) (s : ℂ) : ℂ :=
  ∫ y, lineIntegrand χ s y ∂dy.measure

/-- Absolute convergence and holomorphy throughout the half-plane in Lemma 2.7.2. -/
def TraceConvergenceStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (dy : AdditiveHaarMeasure (TraceZero F E)) (χ : Quasicharacter E),
    (∀ a, ‖(χ a : ℂ)‖ = 1) → ∀ s : ℂ, s.re < 1 / 2 →
      Integrable (lineIntegrand χ s) dy.measure ∧ AnalyticAt ℂ (lineIntegral dy χ) s

end Langlands.Endoscopy.SU21
