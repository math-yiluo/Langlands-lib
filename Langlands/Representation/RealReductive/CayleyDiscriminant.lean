import Langlands.Representation.RealReductive.CartanWeylDenominator
import Langlands.Representation.RealReductive.CartanExponentialDiscriminant
import Langlands.Representation.RealReductive.UnitaryCoefficientDerivative

/-! # The Weyl discriminant in the quadratic coordinate of a Cayley pair -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open Filter Set Topology
open scoped ContDiff

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup A G}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The discriminant of a translated exponential is real analytic. -/
theorem analyticOnNhd_weylDiscriminant_mul_exp (s : G) {f : E → R.lieAlgebra}
    (hf : AnalyticOnNhd ℝ f univ) :
    AnalyticOnNhd ℝ (fun x => R.weylDiscriminant (s * R.exp (f x))) univ := by
  let g x := R.toUnits (s * R.exp (f x))
  have hg : AnalyticOnNhd ℝ (fun x => (g x : A)) univ := by
    simp only [g, map_mul, Units.val_mul, coe_toUnits_exp]
    intro x hx
    exact analyticAt_const.mul ((NormedSpace.exp_analytic _).comp
      (R.lieAlgebra.toSubmodule.subtype.toContinuousLinearMap.analyticAt _ |>.comp (hf x hx)))
  have hn := analyticOnNhd_comp_of_mem_polynomialFunctions hg R.weylDiscriminantNumerator.property
  have hd := analyticOnNhd_comp_of_mem_polynomialFunctions hg
    (leftDeterminantPolynomial (A := A)).property
  have he : (fun x => R.weylDiscriminant (s * R.exp (f x))) =
      fun x => R.weylDiscriminantNumerator.val (g x) /
        (leftDeterminantPolynomial (A := A)).val (g x) ^ Module.finrank ℝ R.lieAlgebra := by
    funext x
    rw [eq_div_iff (pow_ne_zero _ (leftDeterminantPolynomial_ne_zero (g x))), mul_comm]
    exact (R.weylDiscriminantNumerator_apply _).symm
  rw [he]
  intro x hx
  exact (hn x hx).div ((hd x hx).pow _) (pow_ne_zero _ (leftDeterminantPolynomial_ne_zero (g x)))

private theorem cayley_discriminant_positive (hR : R.IsConnectedRealPoints)
    {s : G} {U T V Z : R.lieAlgebra} (hs : R.adjoint s U = U)
    (hUT : ⁅U, T⁆ = V) (hUV : ⁅U, V⁆ = T) (hUZ : ⁅U, Z⁆ = 0)
    (t : ℝ) (ht : 0 < t) (e : ℝ) :
    R.weylDiscriminant (s * R.exp (Z + (1/2 : ℝ) • (T + V) + (e * t^2 / 2) • (T - V))) =
    R.weylDiscriminant (s * R.exp (Z + t • ((1/2 : ℝ) • (T + V) + (e/2) • (T - V)))) := by
  let g := R.exp (Real.log t • U)
  have hc : g * s = s * g := by
    have he := R.exp_adjoint_eq s (Real.log t • U)
    rw [map_smul, hs] at he
    exact (eq_mul_inv_iff_mul_eq.mp he)
  have h₀ : R.adjoint g Z = Z := by
    simpa [g] using adjoint_exp_smul_of_lie_eq_smul (R := R)
      (show ⁅U, Z⁆ = (0 : ℝ) • Z by rw [hUZ, zero_smul]) (Real.log t)
  have hp : R.adjoint g (T + V) = t • (T + V) := by
    simpa [g, Real.exp_log ht] using adjoint_exp_smul_of_lie_eq_smul (R := R)
      (show ⁅U, T + V⁆ = (1 : ℝ) • (T + V) by rw [lie_add, hUT, hUV, one_smul, add_comm]) (Real.log t)
  have hm : R.adjoint g (T - V) = t⁻¹ • (T - V) := by
    simpa [g, Real.exp_neg, Real.exp_log ht] using adjoint_exp_smul_of_lie_eq_smul (R := R)
      (show ⁅U, T - V⁆ = (-1 : ℝ) • (T - V) by rw [lie_sub, hUT, hUV, neg_one_smul, neg_sub]) (Real.log t)
  rw [← R.weylDiscriminant_conj hR g (s * _), ← mul_assoc, hc, mul_assoc, mul_assoc, ← mul_assoc g,
    ← R.exp_adjoint_eq, map_add, map_add, map_smul, map_smul, h₀, hp, hm,
    smul_smul, smul_smul, smul_add t, smul_smul, smul_smul, ← add_assoc]
  rw [show e * t^2 / 2 * t⁻¹ = t * (e/2) by field_simp, mul_comm (1/2 : ℝ)]

/-- Restricting one analytic function of the level to positive and negative squares gives
both discriminants, including for negative axial parameters. -/
theorem exists_cayley_discriminant (hR : R.IsConnectedRealPoints)
    {s : G} {U T V : R.lieAlgebra} (hs : R.adjoint s U = U)
    (hUT : ⁅U, T⁆ = V) (hUV : ⁅U, V⁆ = T) (K : E →L[ℝ] R.lieAlgebra)
    (hK : ∀ Y, ⁅U, K Y⁆ = 0) :
    ∃ W : E × ℝ → ℝ, ContDiff ℝ ∞ W ∧ ∀ (Y : E) (t : ℝ),
      W (Y, t^2) = R.weylDiscriminant (s * R.exp (K Y + t • T)) ∧
      W (Y, -(t^2)) = R.weylDiscriminant (s * R.exp (K Y + t • V)) := by
  let W (p : E × ℝ) := R.weylDiscriminant (s * R.exp (K p.1 + (1/2 : ℝ) • (T + V) +
    (p.2 / 2) • (T - V)))
  have hw : AnalyticOnNhd ℝ W univ := by
    apply analyticOnNhd_weylDiscriminant_mul_exp
    intro p _
    exact ((K.analyticAt _ |>.comp analyticAt_fst).add analyticAt_const).add
      ((analyticAt_snd.div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)).smul analyticAt_const)
  refine ⟨W, hw.contDiff, fun Y t => ?_⟩
  have he (e : ℝ) : (fun r : ℝ => W (Y, e * r ^ 2)) = fun r =>
      R.weylDiscriminant (s * R.exp (K Y + r • ((1/2 : ℝ) • (T + V) + (e/2) • (T - V)))) := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) (z₀ := (1 : ℝ))
    · intro r _
      exact (hw _ (mem_univ _)).comp (analyticAt_const.prod (analyticAt_const.mul (analyticAt_id.pow 2)))
    · apply analyticOnNhd_weylDiscriminant_mul_exp
      intro r _
      exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    · filter_upwards [lt_mem_nhds zero_lt_one] with r hr
      exact cayley_discriminant_positive hR hs hUT hUV (hK Y) r hr e
  constructor
  · simpa only [one_mul, show (1/2 : ℝ) • (T + V) + (1/2 : ℝ) • (T - V) = T by module]
      using congrFun (he 1) t
  · simpa only [neg_one_mul, show (1/2 : ℝ) • (T + V) + (-1/2 : ℝ) • (T - V) = V by module]
      using congrFun (he (-1)) t

end Langlands.RealReductive.RealReductiveGroup
