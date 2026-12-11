import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The factor of the exponential difference at zero -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The integral factor of `exp X - 1`, including its value at `X = 0`. -/
def expDifferenceFactor (X : A) : A := ∫ t : ℝ in (0 : ℝ)..1, exp (t • X)

private theorem continuous_realAlgebra_exp : Continuous (exp : A → A) :=
  continuous_iff_continuousAt.mpr fun X ↦ (exp_analytic (𝕂 := ℝ) X).continuousAt

theorem continuous_expDifferenceFactor : Continuous (expDifferenceFactor : A → A) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (X : A) (t : ℝ) ↦ exp (t • X))
    (continuous_realAlgebra_exp.comp (continuous_snd.smul continuous_fst)) 0 1

@[simp]
theorem expDifferenceFactor_zero : expDifferenceFactor (0 : A) = 1 := by
  simp [expDifferenceFactor]

theorem exp_sub_one_eq_expDifferenceFactor_mul (X : A) :
    exp X - 1 = expDifferenceFactor X * X := by
  let R := (ContinuousLinearMap.mul ℝ A).flip X
  have hC : Continuous (fun t : ℝ ↦ exp (t • X)) :=
    continuous_realAlgebra_exp.comp (continuous_id.smul continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ ↦ hasDerivAt_exp_smul_const X t)
    ((R.continuous.comp hC).intervalIntegrable 0 1)
  rw [zero_smul, one_smul, exp_zero] at h
  change (∫ t : ℝ in (0 : ℝ)..1, R (exp (t • X))) = _ at h
  rw [R.intervalIntegral_comp_comm (hC.intervalIntegrable 0 1)] at h
  exact h.symm

theorem exp_sub_one_eq_mul_expDifferenceFactor (X : A) :
    exp X - 1 = X * expDifferenceFactor X := by
  let L := ContinuousLinearMap.mul ℝ A X
  have hC : Continuous (fun t : ℝ ↦ exp (t • X)) :=
    continuous_realAlgebra_exp.comp (continuous_id.smul continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ ↦ hasDerivAt_exp_smul_const' X t)
    ((L.continuous.comp hC).intervalIntegrable 0 1)
  rw [zero_smul, one_smul, exp_zero] at h
  change (∫ t : ℝ in (0 : ℝ)..1, L (exp (t • X))) = _ at h
  rw [L.intervalIntegral_comp_comm (hC.intervalIntegrable 0 1)] at h
  exact h.symm

theorem commute_expDifferenceFactor (X : A) : Commute (expDifferenceFactor X) X :=
  (exp_sub_one_eq_expDifferenceFactor_mul X).symm.trans (exp_sub_one_eq_mul_expDifferenceFactor X)

theorem eventually_isUnit_expDifferenceFactor :
    ∀ᶠ X : A in 𝓝 0, IsUnit (expDifferenceFactor X) := by
  have hU : IsUnit (expDifferenceFactor (0 : A)) := by simp
  exact continuous_expDifferenceFactor.continuousAt.eventually (Units.isOpen.mem_nhds hU)

end BanachAlgebra

section Endomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Near zero, the powers of the exponential difference and those of the
original endomorphism have identical kernels. -/
theorem eventually_ker_pow_exp_sub_one_eq :
    ∀ᶠ T : E →L[ℝ] E in 𝓝 0, ∀ n : ℕ,
      LinearMap.ker ((exp T - 1) ^ n).toLinearMap = LinearMap.ker (T ^ n).toLinearMap := by
  filter_upwards [eventually_isUnit_expDifferenceFactor (A := E →L[ℝ] E)] with T hT n
  rw [exp_sub_one_eq_expDifferenceFactor_mul, (commute_expDifferenceFactor T).mul_pow]
  have hU : IsUnit ((expDifferenceFactor T ^ n).toLinearMap) :=
    (hT.pow n).map ContinuousLinearMap.toLinearMapRingHom
  exact LinearMap.ker_comp_of_ker_eq_bot _ ((LinearMap.isUnit_iff_ker_eq_bot _).mp hU)

/-- The generalized fixed space of a small exponential is the generalized
zero eigenspace of its generator. -/
theorem eventually_maxGenEigenspace_exp_one_eq :
    ∀ᶠ T : E →L[ℝ] E in 𝓝 0,
      Module.End.maxGenEigenspace (exp T).toLinearMap 1 =
        Module.End.maxGenEigenspace T.toLinearMap 0 := by
  filter_upwards [eventually_ker_pow_exp_sub_one_eq (E := E)] with T hT
  ext x
  simp only [Module.End.mem_maxGenEigenspace, one_smul, zero_smul, sub_zero]
  refine exists_congr fun n ↦ ?_
  have h := SetLike.ext_iff.mp (hT n) x
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.toLinearMap_pow,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one] using h

end Endomorphism

end Langlands.Analysis
