import Langlands.Endoscopy.TateRecoveryStatement
import Mathlib.MeasureTheory.Group.Integral

/-! # Fourier transform of an additive translate in Tate recovery -/

open MeasureTheory
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.TateRecovery

universe u

/-- The translate `y ↦ φ (y + b)` is a test function with integrable Fourier
integrand at each `x`. Its transform acquires the factor `ψ(-b * x)`. -/
theorem translation (F : Type u) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (φ : SchwartzBruhat F) (b : F) : TranslationStatement F ψ μ φ b := by
  have hb : translate φ b ∈ schwartzBruhatSubmodule F :=
    ⟨φ.locallyConstant.comp_continuous (Homeomorph.addRight b).continuous,
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight b)⟩
  refine ⟨hb, fun x => ⟨fourierIntegrand_integrable ψ μ ⟨translate φ b, hb⟩ x, ?_⟩⟩
  calc
    fourierIntegral ψ μ (translate φ b) x =
        ∫ t, ψ.complex ((t + -b) * x) * translate φ b (t + -b) ∂μ.measure :=
      (integral_add_right_eq_self (fun y => ψ.complex (y * x) * translate φ b y) (-b)).symm
    _ = ∫ t, ψ.complex (t * x) * φ t * ψ.complex (-b * x) ∂μ.measure := by
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      change ψ.complex ((t + -b) * x) * φ ((t + -b) + b) = _
      rw [add_assoc, neg_add_cancel, add_zero, add_mul, ψ.complex.map_add_eq_mul,
        mul_right_comm]
    _ = fourierTransform ψ μ φ x * ψ.complex (-b * x) :=
      integral_mul_const _ _

end Langlands.Endoscopy.TateRecovery
