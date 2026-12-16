import Langlands.Analysis.SphericalConvolutionPowers
import Langlands.TraceFormula.SplitSmoothingPowers

/-! # Haar normalization and character twists of convolution powers -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Analysis Langlands.Hecke Langlands.TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical CompactlySupported NNReal

section Transfer
variable {H G : Type*} [Group H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  (p : H →* G) (χ : H →* ℂˣ) (m : Measure H) [IsHaarMeasure m]
  (μ : Measure G) [IsHaarMeasure μ]

/-- Pullback by a group homomorphism twisted by a multiplicative character. -/
def twistedPullback (f : G → ℂ) (x : H) : ℂ := χ x * f (p x)

/-- The scale is independent of both tests and of the character. -/
theorem exists_convolution_scale (hp : IsProperMap p) (hs : Function.Surjective p) :
    ∃ a : ℝ, 0 < a ∧ ∀ (ψ : H →* ℂˣ) (f g : C_c(G, ℂ)) (z : ℂ) (x : H),
      convolutionIntegral m (twistedPullback p ψ f) (fun y => z * twistedPullback p ψ g y) x =
      a * z * twistedPullback p ψ (compactlySupportedMulConvolution μ f g) x := by
  have : (m.map p).IsHaarMeasure := isHaarMeasure_map m p hp.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hp).2
  let a := haarScalarFactor (m.map p) μ
  refine ⟨a, haarScalarFactor_pos_of_isHaarMeasure (m.map p) μ, ?_⟩
  intro ψ f g z x
  let I : G → ℂ := fun y => f y * g (y⁻¹ * p x)
  have hI : Continuous I := f.continuous.mul (g.continuous.comp (continuous_inv.mul continuous_const))
  have he : (∫ y, I (p y) ∂m) = (a : ℂ) * ∫ y, I y ∂μ := by
    rw [← integral_map hp.continuous.measurable.aemeasurable hI.aestronglyMeasurable,
      isMulLeftInvariant_eq_smul (m.map p) μ, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
  calc
    _ = (ψ x : ℂ) * z * ∫ y, I (p y) ∂m := by
      rw [convolutionIntegral, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      have hψ : (ψ y : ℂ) * (ψ (y⁻¹ * x) : ℂ) = (ψ x : ℂ) := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
      simp only [twistedPullback, I, map_mul p, map_inv p]
      linear_combination z * f (p y) * g ((p y)⁻¹ * p x) * hψ
    _ = _ := by
      rw [he, twistedPullback, compactlySupportedMulConvolution_apply]
      dsimp only [I]
      ring

variable [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]

/-- For the ordered fibre convolution, every additional factor contributes
one power of the same positive change of measure. -/
theorem exists_power_scale (hp : IsProperMap p) (hs : Function.Surjective p) :
    ∃ a : ℝ, 0 < a ∧ ∀ (ψ : H →* ℂˣ) (f : C_c(G, ℂ)),
      Continuous (twistedPullback p ψ f) → HasCompactSupport (twistedPullback p ψ f) →
      ∀ (j : ℕ) (x : H), positiveConvolutionPower m (twistedPullback p ψ f) j x =
        (a : ℂ) ^ j * twistedPullback p ψ (compactlySupportedMulConvolutionPowers μ f j) x := by
  obtain ⟨a, ha, h⟩ := exists_convolution_scale p m μ hp hs
  refine ⟨a, ha, ?_⟩
  intro ψ f hc hcomp j
  induction j with
  | zero => simp [compactlySupportedMulConvolutionPowers]
  | succ j ih =>
    intro x
    rw [positiveConvolutionPower_succ m hc hcomp, funext ih, h,
      compactlySupportedMulConvolutionPowers, pow_succ']

end Transfer
end Langlands.KazhdanPatterson.KPArchRadial
