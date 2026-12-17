import Langlands.Endoscopy.SU21.Induced
import Mathlib.MeasureTheory.Measure.Prod

/-! # Absolute convergence and mapping properties of the rank-one integrals

AGIKMS §2.7, p. 60. Analytic continuation is a separate issue.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v

/-- Convergence in the indicated half-planes and the two linear maps for `Re s > 0`. -/
def JacquetStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ),
    (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) → ∀ s : ℂ,
    (-1 / 2 < s.re → ∀ (f : group F E → ℂ), f ∈ induced s χ μ →
      ∀ (g : group F E) (b : E), Integrable (cell f g b) dy.measure) ∧
    (0 < s.re →
      (∀ (f : group F E → ℂ), f ∈ induced s χ μ → ∀ (g : group F E),
        Integrable (Function.uncurry (cell f g)) (dx.measure.prod dy.measure)) ∧
      (∃ J : induced s χ μ →ₗ[ℂ] induced (-s) (reflected F χ) μ,
        ∀ f, (J f).val = intertwine dx dy f.val) ∧
      ∀ ψE : UnitaryAdditiveCharacter E,
        ∃ Ω : induced s χ μ →ₗ[ℂ] ℂ, ∀ f, Ω f = whittaker ψE dx dy f.val)

end Langlands.Endoscopy.SU21
