import Langlands.Endoscopy.SU21.Induced

/-! # A compactly supported difference for the Whittaker functional -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v

section

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]

/-- Right translation by the displayed upper unipotent element. -/
def rightN (b : E) (c : TraceZero F E) (f : group F E → ℂ) : group F E → ℂ :=
  fun g => f (g * n b c)

variable [TopologicalSpace E] [MeasurableSpace E]

/-- The two integrability conditions needed for the iterated Whittaker integral. -/
def WhittakerIntegrable (ψE : UnitaryAdditiveCharacter E)
    (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (f : group F E → ℂ) : Prop :=
  (∀ b, Integrable (cell f 1 b) dy.measure) ∧
    Integrable (fun b => ∫ c, cell f 1 b c * ψE.complex (-b) ∂dy.measure) dx.measure

/-- Use a shift `u` with `ψE u ≠ 1` to cancel the value on the closed cell. -/
def regularWhittaker (ψE : UnitaryAdditiveCharacter E)
    (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (u : E) (f : group F E → ℂ) : ℂ :=
  whittaker ψE dx dy (rightN u 0 f - f) / (ψE.complex u - 1)

/-- Linearity on the indicated submodule and equivariance for right translations. -/
def IsWhittakerForm (ψE : UnitaryAdditiveCharacter E) (I : Submodule ℂ (group F E → ℂ))
    (L : (group F E → ℂ) → ℂ) : Prop :=
  ∀ f ∈ I, (∀ g ∈ I, L (f + g) = L f + L g) ∧
    (∀ z : ℂ, L (z • f) = z * L f) ∧
    ∀ b c, rightN b c f ∈ I ∧ L (rightN b c f) = ψE.complex b * L f

end

/-- Existence, uniqueness up to scalar and comparison with the iterated integral. -/
def WhittakerStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (χ : Quasicharacter E)
    (μ : ContinuousMonoidHom (normOne F E) ℂˣ),
    (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) → ∀ s : ℂ,
    let I := induced s χ μ
    ∃ Ω, (∃ f ∈ I, Ω f ≠ 0) ∧ IsWhittakerForm ψE I Ω ∧
      (∀ L, IsWhittakerForm ψE I L → ∃ z : ℂ, ∀ f ∈ I, L f = z * Ω f) ∧
      ∀ f ∈ I,
        (WhittakerIntegrable ψE dx dy f → Ω f = whittaker ψE dx dy f) ∧
        ∀ u : E, ψE.complex u ≠ 1 →
          HasCompactSupport (Function.uncurry (cell (rightN u 0 f - f) 1)) ∧
          Ω f = regularWhittaker ψE dx dy u f

end Langlands.Endoscopy.SU21
