import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitDamping
import Langlands.Endoscopy.GenericIntertwining.LocalCoefficient

/-! # Split archimedean local coefficients on continuous sections -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier

open Langlands.HarmonicAnalysis Langlands.LocalFactor Archimedean MeasureTheory SL2 Complex

namespace Split

variable {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]

/-- The translated and continued target values coincide. The integral defining the
intertwiner is absolutely convergent on the whole group. -/
structure ContinuedComparison (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (f : G F → ℂ) (γ : ℂ) : Prop extends Comparison ψ μ f γ where
  converges : ∀ g : G F, Integrable (fun x => f (chart x * g)) μ.measure
  continuous : Continuous (SL2.intertwine μ f)
  exists_target : ∃ J, Continuation ψ μ (SL2.intertwine μ f) height J
  value : ∀ J, Continuation ψ μ (SL2.intertwine μ f) height J →
    J 0 = stableOmega ψ μ (SL2.intertwine μ f)

variable {ψ : UnitaryAdditiveCharacter F} {μ : AdditiveHaarMeasure F} {f : G F → ℂ} {γ : ℂ}

theorem ContinuedComparison.coefficient (h : ContinuedComparison ψ μ f γ)
    {J : ℂ → ℂ} (hJ : Continuation ψ μ (SL2.intertwine μ f) height J) :
    γ * J 0 = omega ψ μ f := by
  rw [h.value J hJ, h.toComparison.stable]

theorem ContinuedComparison.evaluate (h : ContinuedComparison ψ μ f γ)
    {Λ : (G F → ℂ) → ℂ} {J : ℂ → ℂ} (hJ : Continuation ψ μ (SL2.intertwine μ f) height J)
    (hΛ : Λ (SL2.intertwine μ f) = J 0) :
    LocalCoefficientAt γ (omega ψ μ f) (Λ (SL2.intertwine μ f)) := by
  rw [hΛ]
  exact h.coefficient hJ

theorem Comparison.of_bounds [BorelSpace F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
    {a b : ℝ} (h : Comparison ψ μ f γ) (hf : Continuous f)
    (hs : UpperNorm a f) (ha : (Module.finrank ℝ F : ℝ) < a)
    (ht : UpperNorm b (SL2.intertwine μ f)) (hb : (Module.finrank ℝ F : ℝ) - 1 < b) :
    ContinuedComparison ψ μ f γ := by
  have hc := hs.continuous_intertwine μ hf ha
  have he := (exists_shift ψ).choose_spec
  have hd := (h.target _ he).1
  refine ⟨h, hs.intertwine_integrable μ hf ha, hc,
    ht.continuation ψ μ hc hb he hd, fun J hJ => ?_⟩
  have hv := hJ.translate (hc.comp continuous_chart).measurable continuous_height.measurable
    height_nonneg hd (ht.moment μ.measure hc hb _)
  exact (eq_div_iff (sub_ne_zero.mpr he.symm)).mpr ((mul_comm _ _).trans hv)

end Split

namespace RealRoot

/-- The real split identity, with the Haar scale paired to the additive character. -/
theorem continuedComparison (d : RealCharacterData) (a : ℝˣ) (c : NNReal) (hc : 0 < c)
    (h : (c : ℝ) ^ 2 = |(a : ℝ)|) {s : ℂ} (h₀ : 0 < (s + d.exponent).re)
    (h₁ : (s + d.exponent).re < 1) {f : G ℝ → ℂ} (hl : Split.UpperLaw 1 d.character s f)
    (hf : Continuous f) :
    Split.ContinuedComparison (realScaledCharacter a) (realScaledMeasure c hc) f
      (d.gammaValue a c hc (point d s h₀ h₁)) := by
  have hs := upperNorm d hl
  have ha : (Module.finrank ℝ ℝ : ℝ) < (s + d.exponent).re + 1 := by simpa using h₀
  have ht := hl.intertwine (realScaledMeasure c hc) (by intro x; simp [Algebra.norm_self])
  have hb : (Module.finrank ℝ ℝ : ℝ) - 1 < (-s + d.inverse.exponent).re + 1 := by
    change _ < (-s + -d.exponent).re + 1
    simp only [Module.finrank_self, Nat.cast_one, add_re, neg_re] at *
    linarith
  exact (comparison d a c hc h h₀ h₁ hl (hf.comp continuous_chart)
    (hs.integrable volume hf ha)).of_bounds hf hs ha (upperNorm d.inverse ht) hb

end RealRoot

namespace ComplexRoot
open ComplexTate

local instance : Measure.IsAddHaarMeasure measure :=
  Measure.IsAddHaarMeasure.smul volume (by simp) (by simp)

/-- The complex split identity, with the trace character and its paired Haar scale. -/
theorem continuedComparison (d : ComplexCharacterData) (a : ℂˣ) (c : NNReal) (hc : 0 < c)
    (h : (c : ℝ) = ‖(a : ℂ)‖) {s : ℂ} (h₀ : 0 < (s + d.exponent).re)
    (h₁ : (s + d.exponent).re < 1 / 2) {f : G ℂ → ℂ} (hl : Split.UpperLaw 2 d.character s f)
    (hf : Continuous f) :
    Split.ContinuedComparison (complexScaledCharacter a) (complexScaledMeasure c hc) f
      (d.gammaValue a c hc (point d s h₀ (by linarith))) := by
  have hs := upperNorm d hl
  have ha : (Module.finrank ℝ ℂ : ℝ) < 2 * (s + d.exponent).re + 2 := by
    rw [finrank_real_complex]
    push_cast
    linarith
  have ht := hl.intertwine (complexScaledMeasure c hc) (by
    intro x
    rw [Algebra.norm_complex_apply, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖x‖)])
  have hb : (Module.finrank ℝ ℂ : ℝ) - 1 < 2 * (-s + d.inverse.exponent).re + 2 := by
    change _ < 2 * (-s + -d.exponent).re + 2
    simp only [finrank_real_complex, Nat.cast_ofNat, add_re, neg_re] at *
    linarith
  exact (comparison d a c hc h h₀ h₁ hl (hf.comp continuous_chart)
    (hs.integrable measure hf ha)).of_bounds hf hs ha (upperNorm d.inverse ht) hb

end ComplexRoot
end Langlands.Endoscopy.GenericIntertwining.RootFourier
