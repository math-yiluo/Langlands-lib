import Langlands.Analysis.HolomorphicMonodromyGrowth
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Evaluation on a finite-dimensional family of solutions -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- In finite dimension, differentiability of an operator-valued function follows
from differentiability after evaluation on each vector. -/
theorem differentiableOn_continuousLinearMap_of_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → V →L[ℂ] E} {s : Set X}
    (hF : ∀ v, DifferentiableOn ℂ (fun z => F z v) s) :
    DifferentiableOn ℂ F s := by
  let b := Module.finBasis ℂ V
  let coord i : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  let term i (z : X) := ContinuousLinearMap.smulRightL ℂ V E (coord i) (F z (b i))
  have hterm (i : Fin (Module.finrank ℂ V)) : DifferentiableOn ℂ (term i) s :=
    (ContinuousLinearMap.smulRightL ℂ V E (coord i)).differentiable.comp_differentiableOn (hF (b i))
  refine (DifferentiableOn.fun_sum (u := Finset.univ) (fun i _ => hterm i)).congr ?_
  intro z _
  ext v
  simp only [sum_apply, term, ContinuousLinearMap.smulRightL_apply_apply]
  change F z v = ∑ i, (b.repr v i) • F z (b i)
  simpa only [map_sum, map_smul] using congrArg (F z) (b.sum_repr v).symm

variable {ι : Type*} [Fintype ι]
  {A : ι → (ι → ℂ) → E →L[ℂ] E} {U : Set (ι → ℂ)}

/-- Evaluation of a linear family of solutions, extended by zero off the solution domain. -/
def restrictedSystemEvaluation
    (φ : V →ₗ[ℂ] restrictedHolomorphicSystemSolutions A U) (z : ι → ℂ) : V →L[ℂ] E := by
  classical
  exact if hz : z ∈ U then LinearMap.toContinuousLinearMap
    ((LinearMap.proj ⟨z, hz⟩).comp ((restrictedHolomorphicSystemSolutions A U).subtype.comp φ))
    else 0

theorem restrictedSystemEvaluation_apply
    (φ : V →ₗ[ℂ] restrictedHolomorphicSystemSolutions A U) {z : ι → ℂ}
    (hz : z ∈ U) (v : V) :
    restrictedSystemEvaluation φ z v = (φ v : U → E) ⟨z, hz⟩ := by
  classical
  rw [restrictedSystemEvaluation, dite_eq_left hz]
  rfl

theorem differentiableOn_restrictedSystemEvaluation
    (φ : V →ₗ[ℂ] restrictedHolomorphicSystemSolutions A U) :
    DifferentiableOn ℂ (restrictedSystemEvaluation φ) U := by
  apply differentiableOn_continuousLinearMap_of_apply
  intro v
  obtain ⟨F, hF, hφ⟩ := (φ v).property
  have hdiff : DifferentiableOn ℂ F U := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  refine hdiff.congr ?_
  intro z hz
  rw [restrictedSystemEvaluation_apply φ hz, ← hφ]
  rfl

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Grönwall's inequality gives an operator norm estimate in terms of
evaluation at the initial point. -/
theorem norm_restrictedSystemEvaluation_le
    (φ : V →ₗ[ℂ] restrictedHolomorphicSystemSolutions A U)
    {x y : ι → ℂ} (hx : x ∈ U) (hy : y ∈ U)
    (hseg : segment ℝ x y ⊆ U) {M : ℝ} (hA : ∀ z ∈ segment ℝ x y, ∀ i, ‖A i z‖ ≤ M) :
    ‖restrictedSystemEvaluation φ y‖ ≤ ‖restrictedSystemEvaluation φ x‖ *
      Real.exp ((Fintype.card ι : ℝ) * M * ‖y - x‖) := by
  let B := Real.exp ((Fintype.card ι : ℝ) * M * ‖y - x‖)
  refine (restrictedSystemEvaluation φ y).opNorm_le_bound
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun v => ?_
  obtain ⟨F, hF, hφ⟩ := (φ v).property
  have heval {z : ι → ℂ} (hz : z ∈ U) : restrictedSystemEvaluation φ z v = F z := by
    rw [restrictedSystemEvaluation_apply φ hz, ← hφ]
    rfl
  calc
    ‖restrictedSystemEvaluation φ y v‖ ≤ ‖restrictedSystemEvaluation φ x v‖ * B := by
      rw [heval hx, heval hy]
      exact norm_le_of_mem_holomorphicSystemSolutions hF hseg hA
    _ ≤ (‖restrictedSystemEvaluation φ x‖ * ‖v‖) * B :=
      mul_le_mul_of_nonneg_right ((restrictedSystemEvaluation φ x).le_opNorm v) (Real.exp_pos _).le
    _ = _ := mul_right_comm _ _ _

theorem hasLogarithmicExponentialGrowth_restrictedSystemEvaluation
    {r : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ z ∈ puncturedPolydisc r, ∀ i, ‖A i z‖ ≤ M)
    (φ : V →ₗ[ℂ] restrictedHolomorphicSystemSolutions
      (fun i w => A i (coordinateExp w)) (logarithmicDomain r)) :
    HasLogarithmicExponentialGrowth r (restrictedSystemEvaluation φ) := by
  let x : ι → ℂ := fun i => ((r i - 1 : ℝ) : ℂ)
  have hx : x ∈ logarithmicDomain r := by
    intro i
    simpa only [x, Complex.ofReal_re] using sub_lt_self (r i) zero_lt_one
  let K := (Fintype.card ι : ℝ) * M
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hM
  refine ⟨‖restrictedSystemEvaluation φ x‖ * Real.exp (K * (Real.pi + ‖x‖)), K,
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le, ?_⟩
  intro w hw him
  let S := ∑ i, |(w i).re|
  have hstrip : ‖w‖ ≤ S + Real.pi := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (Finset.single_le_sum (fun j _ => abs_nonneg (w j).re) (Finset.mem_univ _))
        (him i))
  have hseg := (convex_logarithmicDomain r).segment_subset hx hw
  have hbound := norm_restrictedSystemEvaluation_le φ hx hw hseg
    (fun z hz i => hA (coordinateExp z) (mapsTo_coordinateExp r (hseg hz)) i)
  refine hbound.trans ?_
  have hsub : ‖w - x‖ ≤ S + (Real.pi + ‖x‖) := by
    rw [← add_assoc]
    exact (norm_sub_le _ _).trans (add_le_add hstrip le_rfl)
  calc
    _ ≤ ‖restrictedSystemEvaluation φ x‖ * Real.exp (K * (S + (Real.pi + ‖x‖))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsub hK))
        (norm_nonneg _)
    _ = _ := by
      rw [mul_add, Real.exp_add]
      change _ = ‖restrictedSystemEvaluation φ x‖ * Real.exp (K * (Real.pi + ‖x‖)) *
        Real.exp (K * S)
      ring

end Langlands.Analysis
