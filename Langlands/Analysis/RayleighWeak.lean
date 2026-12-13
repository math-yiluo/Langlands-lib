import Langlands.Analysis.RayleighSpectral
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Weighted energy bounds on vectors with weak derivatives -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis.RayleighSystem

open scoped RealInnerProductSpace

variable {ι V H W : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (D : RayleighSystem Unit ι V H) (J : V →ₗ[ℝ] W) (T : Module.End ℝ V)

/-- Pairings for a vector `w` with weak first derivatives `y` and test value `F`
when `T` represents the test pairing on the common domain. -/
def WeakData (w : H) (y : ι → H) (F : W) : Prop :=
  (∀ i u, ⟪D.incl (D.op i () u), w⟫ = ⟪D.incl u, y i⟫) ∧
  (∀ u, ⟪D.incl (T u), w⟫ = ⟪J u, F⟫)

variable {D J T}

private theorem twice_inner_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (x y : U) : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  nlinarith [real_inner_le_norm x y, sq_nonneg (‖x‖ - ‖y‖)]

private theorem weak_lower {X : Type*} {A j : X → H} {c B : ℝ} {w : H}
    (hd : DenseRange A) (hc : 0 < c)
    (h : ∀ u, c * ‖j u‖ ^ 2 ≤ ⟪A u, j u⟫)
    (hw : ∀ u, 2 * ⟪A u, w⟫ ≤ ⟪A u, j u⟫ + B) : c * ‖w‖ ^ 2 ≤ B := by
  have haux (x : H) : c * (2 * ⟪x, w⟫) ≤ ‖x‖ ^ 2 + c * B := by
    refine hd.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
    have hp := twice_inner_le (A u) (c • j u)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow] at hp
    linarith [mul_le_mul_of_nonneg_left (h u) hc.le, mul_le_mul_of_nonneg_left (hw u) hc.le]
  have hx := haux (c • w)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, mul_pow] at hx
  apply le_of_mul_le_mul_left _ hc
  linarith

/-- Transfer a lower bound from the domain to any weak data. The weighted
operator only needs dense range in the ambient space. -/
theorem WeakData.lower {w : H} {y : ι → H} {F : W} (hw : D.WeakData J T w y F)
    (hT : ∀ u, ⟪D.incl (T u), D.incl u⟫ = ‖J u‖ ^ 2)
    {a t c : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hd : DenseRange fun u => D.incl (a • D.laplace () u + t • T u))
    (h : ∀ u, c * ‖D.incl u‖ ^ 2 ≤ a * (∑ i, ‖D.incl (D.op i () u)‖ ^ 2) + t * ‖J u‖ ^ 2) :
    c * ‖w‖ ^ 2 ≤ a * (∑ i, ‖y i‖ ^ 2) + t * ‖F‖ ^ 2 := by
  by_cases hc : 0 < c
  · have hq (u : V) : ⟪D.incl (a • D.laplace () u + t • T u), D.incl u⟫ =
        a * (∑ i, ‖D.incl (D.op i () u)‖ ^ 2) + t * ‖J u‖ ^ 2 := by
      rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hT, real_inner_comm, D.laplace_pairing]
    refine weak_lower (j := D.incl) hd hc (fun u => (h u).trans_eq (hq u).symm) fun u => ?_
    rw [hq, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hw.2]
    have hp : 2 * ⟪D.incl (D.laplace () u), w⟫ ≤
        (∑ i, ‖D.incl (D.op i () u)‖ ^ 2) + ∑ i, ‖y i‖ ^ 2 := by
      simp only [laplace, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
        sum_inner, hw.1, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => twice_inner_le _ _
    linarith [mul_le_mul_of_nonneg_left hp ha,
      mul_le_mul_of_nonneg_left (twice_inner_le (J u) F) ht]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) (sq_nonneg _)).trans (by positivity)

end Langlands.Analysis.RayleighSystem
