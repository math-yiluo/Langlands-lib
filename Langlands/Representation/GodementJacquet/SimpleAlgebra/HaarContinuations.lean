import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Transport of particular local tests between additive Haar measures -/

noncomputable section

open MeasureTheory
open scoped NNReal

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis Langlands.RankinSelberg

variable {F B : Type*} [Field F] [Ring B] [Algebra F B] [MeasurableSpace B]

/-- Scaling the additive measure and test multiplies the rational continuation by the
product of the two scalars, and preserves convergence on the same half-plane. -/
theorem HasShiftedSimpleZetaValue.scale_test_measure {q : ℕ} {absF : F → ℝ} {n : ℕ}
    {μ : Measure B} {φ f : B → ℂ} {R : RatFunc ℂ}
    (h : HasShiftedSimpleZetaValue q absF n μ φ f R) (a : ℝ≥0) (b : ℂ) :
    HasShiftedSimpleZetaValue q absF n (a • μ) (fun x => b * φ x) f
      (RatFunc.C (((a : ℝ) : ℂ) * b) * R) := by
  have hmul (s : ℂ) :
      simpleZetaIntegrand absF n (fun x => b * φ x) f s =
        fun x => b * simpleZetaIntegrand absF n φ f s x := by
    funext x
    simp only [simpleZetaIntegrand, mul_assoc]
  obtain ⟨⟨t, ht⟩, hR⟩ := h
  refine ⟨⟨t, fun s hs => ?_⟩, ?_⟩
  · rw [hmul]
    exact ((ht s hs).const_mul b).smul_measure_nnreal
  have he :
      (fun s => simpleZetaIntegral absF n (a • μ) (fun x => b * φ x) f (s + simpleZetaShift n)) =
      fun s => (((a : ℝ) : ℂ) * b) * simpleZetaIntegral absF n μ φ f (s + simpleZetaShift n) := by
    funext s
    simp only [simpleZetaIntegral, hmul, integral_smul_nnreal_measure, integral_const_mul,
      NNReal.smul_def, Complex.real_smul, mul_assoc]
    exact mul_left_comm _ _ _
  rw [he]
  exact hasRationalContinuation_const_mul _ hR

variable [TopologicalSpace F] [TopologicalSpace B] [IsTopologicalAddGroup B] [BorelSpace B]
  [LocallyCompactSpace B] [SecondCountableTopology B]

/-- A fixed test and coefficient with direct and dual continuations for one additive Haar
measure have continuations for every additive Haar measure. The new dual uses the Fourier
transform for the new measure. -/
theorem exists_shiftedSimpleZetaValues_of_addHaar {q : ℕ} {absF : F → ℝ} {n : ℕ}
    (ψ : UnitaryAdditiveCharacter F) (μ ν : Measure B) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (φ f : B → ℂ) {R Rd : RatFunc ℂ}
    (hR : HasShiftedSimpleZetaValue q absF n μ φ f R)
    (hRd : HasShiftedSimpleZetaValue q absF n μ (simpleFourier ψ n μ φ)
      (fun x => f (Ring.inverse x)) Rd) :
    ∃ a : ℝ≥0, 0 < a ∧ ν = a • μ ∧
      HasShiftedSimpleZetaValue q absF n ν φ f (RatFunc.C ((a : ℝ) : ℂ) * R) ∧
      HasShiftedSimpleZetaValue q absF n ν (simpleFourier ψ n ν φ)
        (fun x => f (Ring.inverse x)) (RatFunc.C (((a : ℝ) : ℂ) ^ 2) * Rd) := by
  let a := Measure.addHaarScalarFactor ν μ
  have hscale : ν = a • μ := Measure.isAddLeftInvariant_eq_smul ν μ
  have ha : 0 < a := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ
  refine ⟨a, ha, hscale, ?_, ?_⟩
  · rw [hscale]
    simpa only [one_mul, mul_one] using HasShiftedSimpleZetaValue.scale_test_measure hR a 1
  · rw [hscale]
    have hf :
        simpleFourier ψ n (a • μ) φ = fun y => ((a : ℝ) : ℂ) * simpleFourier ψ n μ φ y := by
      funext y
      simp only [simpleFourier, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    rw [hf, pow_two]
    exact HasShiftedSimpleZetaValue.scale_test_measure hRd a _

end Langlands.GodementJacquet.SimpleAlgebra
