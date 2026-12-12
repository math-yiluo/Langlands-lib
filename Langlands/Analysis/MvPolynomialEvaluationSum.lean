import Langlands.Analysis.FiniteDimensionalInterpolation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Summing bounded-degree complex polynomials from real evaluations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

open MvPolynomial

variable {σ κ : Type*} [Fintype σ]

/-- Real evaluations on a nonempty open set determine a complex polynomial. -/
theorem mvPolynomial_eq_of_eval_eq_on_open {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p q : MvPolynomial σ ℂ}
    (h : ∀ x ∈ U, p.eval (fun i => (x i : ℂ)) = q.eval (fun i => (x i : ℂ))) :
    p = q := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let S (i : σ) : Set ℂ := Complex.ofReal '' Set.Ioo (x i - ε) (x i + ε)
  have hS (i : σ) : (S i).Infinite :=
    (Set.Ioo_infinite (show x i - ε < x i + ε by linarith)).image Complex.ofReal_injective.injOn
  apply MvPolynomial.funext_set S hS
  intro z hz
  choose y hy hyz using fun i => hz i (Set.mem_univ i)
  have hyU : y ∈ U := hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩)
  rw [← funext hyz]
  exact h y hyU

/-- Absolute summability of real evaluations on a nonempty open set gives a polynomial sum
with the same degree bound. Its evaluation is the absolute sum at every real point. -/
theorem exists_hasSum_eval_of_bounded_totalDegree (p : κ → MvPolynomial σ ℂ) (d : ℕ)
    {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hdeg : ∀ k, (p k).totalDegree ≤ d)
    (habs : ∀ x ∈ U, Summable fun k => ‖(p k).eval (fun i => (x i : ℂ))‖) :
    ∃ q : MvPolynomial σ ℂ, q.totalDegree ≤ d ∧ ∀ x : σ → ℝ,
      (Summable fun k => ‖(p k).eval (fun i => (x i : ℂ))‖) ∧
      HasSum (fun k => (p k).eval (fun i => (x i : ℂ))) (q.eval (fun i => (x i : ℂ))) := by
  classical
  let D := restrictTotalDegree σ ℂ d
  let ev : MvPolynomial σ ℂ →ₗ[ℂ] (U → ℂ) :=
    LinearMap.pi fun x => (aeval fun i => (x.val i : ℂ)).toLinearMap
  have hev : Function.Injective ev := by
    intro p₁ p₂ hp
    exact mvPolynomial_eq_of_eval_eq_on_open hU hne (fun x hx => congrFun hp ⟨x, hx⟩)
  let W := D.map ev
  have : FiniteDimensional ℂ W := Module.Finite.map D ev
  obtain ⟨m, pts, ℓ, hℓ, hinterp⟩ := exists_interpolation W
  choose b hb hbEval using hℓ
  have hp (k : κ) : p k ∈ D := (mem_restrictTotalDegree _ _ _).mpr (hdeg k)
  have hpoly (k : κ) : p k = ∑ j : Fin m, ev (p k) (pts j) • b j := by
    apply hev
    funext x
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbEval]
    exact hinterp _ ⟨p k, hp k, rfl⟩ x
  let a (j : Fin m) (k : κ) := ev (p k) (pts j)
  let s (j : Fin m) := ∑' k, a j k
  have hsa (j : Fin m) : Summable fun k => ‖a j k‖ := habs (pts j).val (pts j).property
  let q := ∑ j : Fin m, s j • b j
  have hq : q ∈ D := Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hb j))
  refine ⟨q, (mem_restrictTotalDegree _ _ _).mp hq, fun x => ?_⟩
  let e := eval (fun i => (x i : ℂ))
  have hqeval : e q = ∑ j, s j * e (b j) := by simp [e, q]
  have hpeval (k : κ) : e (p k) = ∑ j, a j k * e (b j) := by
    have h := congrArg e (hpoly k)
    simpa [e, a, smul_eq_mul] using h
  change (Summable fun k => ‖e (p k)‖) ∧ HasSum (fun k => e (p k)) (e q)
  simp_rw [hpeval, hqeval]
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_sum_le Finset.univ _) ?_, ?_⟩
  · exact summable_sum fun j _ => by simpa only [norm_mul] using (hsa j).mul_right ‖e (b j)‖
  · exact hasSum_sum fun j _ => (hsa j).of_norm.hasSum.mul_right (e (b j))

end Langlands.Analysis
