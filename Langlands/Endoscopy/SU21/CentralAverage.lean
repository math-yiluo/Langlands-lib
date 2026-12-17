import Langlands.Endoscopy.SU21.TestSection
import Langlands.Endoscopy.SU21.TraceIntegral

/-! # The central average after intertwining a test section -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v

/-- The pullback of the restricted character by the norm, evaluated as `χ(x x̄)`. -/
def normLift (F : Type u) {E : Type v} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [TopologicalSpace F] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
    (χ : Quasicharacter E) : Quasicharacter E :=
  χ.comp (ContinuousMonoidHom.id Eˣ * barHom F)

/-- The transformed kernel with the scalar involving 2 factored out. -/
def transformedKernel {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]
    [TopologicalSpace F] [TopologicalSpace E] [ValuativeRel E]
    [IsNonarchimedeanLocalField E] [IsModuleTopology F E]
    (s : ℂ) (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E))
    (b : E) (c : TraceZero F E) (p : Eˣ × TraceZero F E) : ℂ :=
  TateRecovery.tateIntegrand (TateRecovery.translate φ b) (normLift F χ) (2 * s) p.1 *
    lineIntegrand (inducingChar χ μ) s p.2 * h (c - scaleLine p.1 p.2 + skew F (p.1 : E) b)

/-- The formula for `J f` on the open cell, followed by the integral in `c`
on the smaller strip, before applying Lemma 2.7.2. -/
def CentralAverageStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] : Prop :=
  letI := borel Eˣ
  ∀ (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ),
    (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) →
    ∀ (s : ℂ), 0 < s.re →
    ∀ (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)) (f : group F E → ℂ),
    IsTestSection s χ μ φ h f → ∀ b : E,
      let two : Eˣ := Units.mk0 2 two_ne_zero
      let d := (χ two : ℂ)⁻¹ * TateRecovery.absPower two (1 / 2 - s)
      let K := transformedKernel s χ μ φ h b
      let ν := (TateRecovery.multiplicativeMeasure dx).prod dy.measure
      let j := cell (intertwine dx dy f) 1 b
      (∀ c, Integrable (K c) ν ∧ j c = d * ∫ p, K c p ∂ν) ∧
      (s.re < 1 / 2 → Integrable (Function.uncurry K) (dy.measure.prod ν) ∧
        Integrable j dy.measure ∧
        (∫ c, j c ∂dy.measure) = d * (∫ c, h c ∂dy.measure) *
          lineIntegral dy (inducingChar χ μ) s *
          ∫ x, TateRecovery.tateIntegrand (TateRecovery.translate φ b) (normLift F χ) (2 * s) x
            ∂TateRecovery.multiplicativeMeasure dx)

end Langlands.Endoscopy.SU21
