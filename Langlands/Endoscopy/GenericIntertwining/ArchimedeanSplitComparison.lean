import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitIntegral
import Langlands.Endoscopy.SL2Jacquet
import Langlands.Endoscopy.SL2FamilyProof

/-! # Split archimedean comparison with the translated Jacquet integral -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier

open Langlands.LocalFactor Archimedean Complex MeasureTheory SL2 Langlands.HarmonicAnalysis

namespace Split

variable {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]

/-- The open-cell calculation with arbitrary nontrivial translation. -/
structure Comparison (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (f : G F → ℂ) (γ : ℂ) : Prop where
  source : Integrable (f ∘ chart) μ.measure
  intertwiner : ∀ b : F, Integrable (fun x => f (chart x * chart b)) μ.measure
  target : ∀ t : F, ψ.complex t ≠ 1 →
    Integrable (SL2.difference t (SL2.intertwine μ f) ∘ chart) μ.measure ∧
    γ * (omega ψ μ (SL2.difference t (SL2.intertwine μ f)) / (1 - ψ.complex t)) = omega ψ μ f

theorem Comparison.stable {ψ : UnitaryAdditiveCharacter F} {μ : AdditiveHaarMeasure F}
    {f : G F → ℂ} {γ : ℂ} (h : Comparison ψ μ f γ) :
    γ * stableOmega ψ μ (SL2.intertwine μ f) = omega ψ μ f :=
  (h.target _ (exists_shift ψ).choose_spec).2

theorem of_transform [NormedSpace ℝ F] (p : Pairing F) (ν : Measure F) (y : F) (c : NNReal)
    {ψ : UnitaryAdditiveCharacter F} {μ : AdditiveHaarMeasure F}
    (hψ : ∀ x, ψ.complex (-x) = p.ψ x y) (hμ : μ.measure = c • ν)
    {f : G F → ℂ} {γ M : ℂ} (hi : Integrable (f ∘ chart) ν)
    (hj : ∀ b : F, Integrable (fun x => f (chart x * chart b)) ν)
    (hγ : γ * ((c : ℂ) * M) = 1)
    (hg : ∀ t, p.ψ t y ≠ 1 → Integrable (RootFourier.difference t (intertwine ν f ∘ chart)) ν ∧
      p.regularized ν t (intertwine ν f ∘ chart) y = M * p.transform ν (f ∘ chart) y) :
    Comparison ψ μ f γ := by
  refine ⟨by rw [hμ]; exact hi.smul_measure_nnreal,
    fun b => by rw [hμ]; exact (hj b).smul_measure_nnreal, ?_⟩
  intro t ht
  have hneg : ψ.complex t = p.ψ (-t) y := by simpa using hψ (-t)
  obtain ⟨hint, hreg⟩ := hg (-t) (hneg ▸ ht)
  have hscale (g : G F) : SL2.intertwine μ f g = (c : ℂ) * intertwine ν f g := by
    rw [SL2.intertwine, hμ, integral_smul_nnreal_measure]
    exact Complex.real_smul
  have hd : SL2.difference t (SL2.intertwine μ f) ∘ chart =
      fun x => (c : ℂ) * RootFourier.difference (-t) (intertwine ν f ∘ chart) x := by
    funext x
    simp only [Function.comp_apply, SL2.difference, hscale, chart_mul_upper,
      RootFourier.difference, sub_neg_eq_add, mul_sub]
  have hω (g : G F → ℂ) : omega ψ μ g = (c : ℂ) * p.transform ν (g ∘ chart) y := by
    simp only [omega, hμ, integral_smul_nnreal_measure, hψ]
    exact Complex.real_smul
  refine ⟨by rw [hd, hμ]; exact (hint.const_mul _).smul_measure_nnreal, ?_⟩
  rw [hω, hω, hd, hneg]
  have hm (g : F → ℂ) : p.transform ν (fun x => (c : ℂ) * g x) y =
      (c : ℂ) * p.transform ν g y := by
    simp only [Pairing.transform, mul_assoc, integral_const_mul]
  rw [hm, mul_div_assoc, mul_div_assoc, ← Pairing.regularized, hreg]
  linear_combination (c : ℂ) * p.transform ν (f ∘ chart) y * hγ

end Split

namespace RealRoot

theorem character (a : ℝˣ) (x : ℝ) :
    (realScaledCharacter a).complex (-x) = pairing.ψ x (-(a : ℝ)) := by
  rw [UnitaryAdditiveCharacter.complex_apply, realScaledCharacter_apply, Real.fourierChar_apply]
  unfold pairing
  dsimp
  congr 1
  push_cast
  ring

theorem comparison (d : RealCharacterData) (a : ℝˣ) (c : NNReal) (hc : 0 < c)
    (h : (c : ℝ) ^ 2 = |(a : ℝ)|) {s : ℂ} (h₀ : 0 < (s + d.exponent).re)
    (h₁ : (s + d.exponent).re < 1) {f : G ℝ → ℂ} (hl : Split.UpperLaw 1 d.character s f)
    (hf : Continuous (f ∘ chart)) (hi : Integrable (f ∘ chart)) :
    Split.Comparison (realScaledCharacter a) (realScaledMeasure c hc) f
      (d.gammaValue a c hc (point d s h₀ h₁)) := by
  have hj := intertwine_chart d h₀ h₁ hl hf hi
  refine Split.of_transform pairing volume (-(a : ℝ)) c (character a)
    (realScaledMeasure_measure c hc) hi (fun b => (hj b).1)
    (gamma_density d a c hc h (point d s h₀ h₁)) ?_
  intro t ht
  exact coefficient d.parity h₀ h₁ (neg_ne_zero.mpr a.ne_zero) ht hf hi (fun b => (hj b).2)

end RealRoot

namespace ComplexRoot

open ComplexTate

theorem character (a : ℂˣ) (x : ℂ) :
    (complexScaledCharacter a).complex (-x) = pairing.ψ x (-(a : ℂ)) := by
  rw [UnitaryAdditiveCharacter.complex_apply, complexScaledCharacter_apply,
    Algebra.trace_complex_apply, Real.fourierChar_apply]
  change _ = traceChar (x * -(a : ℂ))
  rw [traceChar, mul_neg, mul_neg, mul_comm (a : ℂ)]
  congr 1
  push_cast
  ring

theorem scale (c : NNReal) (hc : 0 < c) :
    (complexScaledMeasure c hc).measure = c • ComplexTate.measure := by
  rw [complexScaledMeasure_measure, mul_smul, ComplexTate.measure]
  congr 1

theorem comparison (d : ComplexCharacterData) (a : ℂˣ) (c : NNReal) (hc : 0 < c)
    (h : (c : ℝ) = ‖(a : ℂ)‖) {s : ℂ} (h₀ : 0 < (s + d.exponent).re)
    (h₁ : (s + d.exponent).re < 1 / 2) {f : G ℂ → ℂ} (hl : Split.UpperLaw 2 d.character s f)
    (hf : Continuous (f ∘ chart)) (hi : Integrable (f ∘ chart) measure) :
    Split.Comparison (complexScaledCharacter a) (complexScaledMeasure c hc) f
      (d.gammaValue a c hc (point d s h₀ (by linarith))) := by
  have hh : (s + d.exponent).re < 1 := by linarith
  have hj := intertwine_chart d h₀ hh hl hf hi
  refine Split.of_transform pairing measure (-(a : ℂ)) c (character a)
    (scale c hc) hi (fun b => (hj b).1) (gamma_density d a c hc h (point d s h₀ hh)) ?_
  intro t ht
  exact coefficient d.weight h₀ h₁ (neg_ne_zero.mpr a.ne_zero) ht hf hi (fun b => (hj b).2)

end ComplexRoot
end Langlands.Endoscopy.GenericIntertwining.RootFourier
