import Langlands.Endoscopy.SU21.EntireSection

/-! # Meromorphic continuation of the rank-one intertwiner -/

noncomputable section

open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v

/-- The continued image of `f` is represented by `j s / d s`. The numerator
is an entire family on the reflected parameter line. -/
def IsContinuedImage {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]
    [TopologicalSpace F] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [IsModuleTopology F E] [MeasurableSpace E]
    (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (f : ℂ → group F E → ℂ) (d : ℂ → ℂ) (j : ℂ → group F E → ℂ) : Prop :=
  Differentiable ℂ d ∧ IsEntireSection (reflected F χ) μ (fun s => j (-s)) ∧
    ∀ s : ℂ, 0 < s.re → d s ≠ 0 ∧ ∀ g, j s g = d s * intertwine dx dy (f s) g

/-- One entire denominator works for all entire input sections. -/
def IntertwiningContinuationStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ),
    (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) →
    ∃ d : ℂ → ℂ, ∀ f, IsEntireSection χ μ f → ∃! j, IsContinuedImage dx dy χ μ f d j

end Langlands.Endoscopy.SU21
