import Langlands.Endoscopy.SU21.Whittaker
import Langlands.Endoscopy.SU21.TestSection
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Holomorphic sections and the Whittaker functional -/

noncomputable section

open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v

/-- A smooth family of induced vectors with entire evaluations. Local constancy in
`g` is simultaneous for all parameters. -/
def IsEntireSection {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (f : ℂ → group F E → ℂ) : Prop :=
  (∀ s, f s ∈ induced s χ μ) ∧ IsLocallyConstant (Function.swap f) ∧
    ∀ g, Differentiable ℂ (fun s => f s g)

/-- All vectors admit entire lifts. Fixed tensor data give such families, and
Whittaker evaluation on any such family continues the integral holomorphically. -/
def EntireSectionStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ),
    (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) →
    (∀ (z : ℂ) (v : group F E → ℂ), v ∈ induced z χ μ →
      ∃ f, IsEntireSection χ μ f ∧ f z = v) ∧
    (∀ (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)),
      ∃ f, IsEntireSection χ μ f ∧ ∀ s, IsTestSection s χ μ φ h (f s)) ∧
    ∀ (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
      (dy : AdditiveHaarMeasure (TraceZero F E)) (u : E), ψE.complex u ≠ 1 →
      ∀ f, IsEntireSection χ μ f →
        Differentiable ℂ (fun s => regularWhittaker ψE dx dy u (f s)) ∧
        ∀ s : ℂ, 0 < s.re → WhittakerIntegrable ψE dx dy (f s) ∧
          regularWhittaker ψE dx dy u (f s) = whittaker ψE dx dy (f s)

end Langlands.Endoscopy.SU21
