import Langlands.Endoscopy.TateRecoveryStatement
import Langlands.Endoscopy.TateRecoveryZetaFourier
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Recovering the weighted Fourier transform from translated Tate integrals -/

open MeasureTheory
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.TateRecovery

universe u

/-- AGIKMS Lemma 2.7.1 over a nonarchimedean local field. Both stages of
integration converge absolutely for every complex parameter. -/
theorem recovery (F : Type u) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [TotallyDisconnectedSpace F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (φ : SchwartzBruhat F) (χ : Quasicharacter F) (s : ℂ) (a : Fˣ) :
    RecoveryStatement F ψ μ φ χ s a := by
  intro hself hχ ha g
  obtain ⟨hΦ, _, _, _, hb⟩ := zetaFourier F ψ μ φ χ s hself hχ ha
  let Φ : SchwartzBruhat F := ⟨auxiliary ψ μ φ χ s, hΦ⟩
  let K := fun b : F => ψ.complex (b * -(a : F)) * fourierTransform ψ μ Φ b
  have hg : g = fun b => K (-b) := by
    funext b
    dsimp only [g, K]
    rw [(hb b).2.2.2.2, neg_mul_neg, mul_comm b (a : F), mul_comm]
    rfl
  rw [hg]
  refine ⟨fun b => (hb b).2.2.1, ((hself Φ).1 (-(a : F))).comp_neg, ?_, ?_⟩
  · rw [integral_neg_eq_self K μ.measure]
    change fourierIntegral ψ μ (fourierTransform ψ μ Φ) (-(a : F)) = Φ a
    rw [(hself Φ).2, neg_neg]
  · rw [auxiliary_coe, tateIntegrand, ← Units.val_inv_eq_inv_val]
    rfl

end Langlands.Endoscopy.TateRecovery
