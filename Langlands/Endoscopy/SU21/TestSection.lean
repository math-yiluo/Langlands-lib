import Langlands.Endoscopy.SU21.Induced
import Langlands.Endoscopy.SU21.TraceMeasure

/-! # Sections supported on the open cell and nonvanishing of the Whittaker functional -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v

/-- A section with prescribed tensor product on the open cell. -/
def IsTestSection {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (s : ℂ) (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)) (f : group F E → ℂ) : Prop :=
  f ∈ induced s χ μ ∧ ∀ b c, cell f 1 b c = φ b * h c

/-- Existence and uniqueness for arbitrary tensor data, the Whittaker evaluation,
and the availability of data detecting the coefficient as in Proposition 2.7.4. -/
def TestSectionStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] : Prop :=
  letI := LocalFieldTopology.totallyDisconnectedSpace F
  letI := LocalFieldTopology.totallyDisconnectedSpace E
  ∀ (ψ : UnitaryAdditiveCharacter F) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)),
    let ψE := ψ.tracePullback (E := E)
    IsSelfDual ψE dx → LineSelfDual ψ dy →
    (∃ (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)),
      TateRecovery.SupportedAway (fourierTransform ψE dx φ) ∧
      fourierTransform ψE dx φ (-1) * lineFourier ψ dy h 0 ≠ 0) ∧
    ∀ (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ),
      (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) →
      ∀ (s : ℂ) (φ : SchwartzBruhat E) (h : SchwartzBruhat (TraceZero F E)),
        (∃! f, IsTestSection s χ μ φ h f) ∧
        ∀ f, IsTestSection s χ μ φ h f →
          whittaker ψE dx dy f = fourierTransform ψE dx φ (-1) * lineFourier ψ dy h 0

end Langlands.Endoscopy.SU21
