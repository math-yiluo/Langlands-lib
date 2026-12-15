import Langlands.Global.GeneralLinearResidualIntervalGroupedShift
import Mathlib.Analysis.Complex.AbsMax

/-! # Uniform bounds after cancellation on an auxiliary complex line -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Metric Set Submodule
open scoped RealInnerProductSpace
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual

/-- Removing a product of monic linear factors from a bound on a disc.
The loss depends only on their number and the radius budget per factor. -/
theorem norm_le_of_cleared_disc {ι : Type*} (S : Finset ι) (q : ι → ℂ)
    {R M : ℝ} (hR : 0 < R) (x : ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closedBall x (S.card * R)))
    (hb : ∀ z ∈ closedBall x (S.card * R), ‖(∏ i ∈ S, (z - q i)) * f z‖ ≤ M) :
    ‖f x‖ ≤ (2 / R) ^ S.card * M := by
  classical
  induction S using Finset.induction_on generalizing x f with
  | empty => simpa using hb x (by simp)
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hf hb
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    have step (y : ℂ) (hy : y ∈ closedBall x R) (hd : R / 2 ≤ dist y (q i)) :
        ‖f y‖ ≤ 2 / R * ((2 / R) ^ S.card * M) := by
      have hs : closedBall y (S.card * R) ⊆ closedBall x (S.card * R + R) := by
        intro z hz
        exact mem_closedBall.mpr ((dist_triangle z y x).trans
          (add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy)))
      have hh := ih y (fun z => (z - q i) * f z)
        ((differentiableOn_id.sub_const _).mul (hf.mono hs)) (by
          intro z hz
          rw [← mul_assoc, mul_comm (∏ j ∈ S, (z - q j))]
          simpa only [Finset.prod_insert hi] using hb z (hs hz))
      rw [norm_mul, ← dist_eq_norm] at hh
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      nlinarith [mul_le_mul_of_nonneg_right hd (norm_nonneg (f y))]
    by_cases h : R / 2 ≤ dist x (q i)
    · exact step x (mem_closedBall_self hR.le) h
    have hf' : DifferentiableOn ℂ f (closedBall x R) :=
      hf.mono (closedBall_subset_closedBall (le_add_of_nonneg_left (by positivity)))
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball x R) isBounded_ball
      ⟨hf'.mono ball_subset_closedBall, hf'.continuousOn.mono closure_ball_subset_closedBall⟩
      _ (subset_closure (mem_ball_self hR))
    intro z hz
    rw [frontier_ball x hR.ne', mem_sphere] at hz
    exact step z (mem_closedBall.mpr hz.le) (by
      linarith [dist_triangle z (q i) x, dist_comm x (q i)])

variable {k : ℕ} {m d : Fin k → ℕ} {u : IntervalCentreEuclideanSpace m d}

/-- At each strip point take an auxiliary holomorphic slice through the
value, and bound the product with a fixed number of moving linear factors. -/
def HasClearedIntervalStripDecay {ι : Type*} (S : Finset ι) (hu : ‖u‖ = 1)
    (b a : ℝ) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) : Prop :=
  ∃ (R M p : ℝ), 0 < R ∧ 0 ≤ M ∧ (Module.finrank ℝ (IntervalCentreEuclideanSpace m d) : ℝ) < p ∧
    ∀ w ζ, ζ.re ∈ Icc b a → ∃ (f : ℂ → ℂ) (q : ι → ℂ), f 0 = g w ζ ∧
      DifferentiableOn ℂ f (closedBall 0 (S.card * R)) ∧
      ∀ z ∈ closedBall 0 (S.card * R), ‖(∏ i ∈ S, (z - q i)) * f z‖ ≤
        M * (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ (-p)

namespace HasClearedIntervalStripDecay
variable {ι : Type*} {S : Finset ι} {hu : ‖u‖ = 1} {b a : ℝ} {g : (ℝ ∙ u)ᗮ → ℂ → ℂ}

theorem decay (h : HasClearedIntervalStripDecay S hu b a g) :
    HasIntervalCentreStripDecay hu b a g := by
  obtain ⟨R, M, p, hR, hM, hp, hb⟩ := h
  refine ⟨(2 / R) ^ S.card * M, p, by positivity, hp, ?_⟩
  intro w ζ hζ
  obtain ⟨f, q, he, hf, hq⟩ := hb w ζ hζ
  rw [← he, mul_assoc]
  exact norm_le_of_cleared_disc S q hR 0 f hf hq

theorem regular (h : HasClearedIntervalStripDecay S hu b a g)
    (hd : ∀ᵐ w, DifferentiableOn ℂ (g w) (Icc b a ×ℂ univ))
    (hm : Measurable (Function.uncurry g)) : IsRegularIntervalStrip hu b a g :=
  ⟨hd, hm, h.decay⟩

end HasClearedIntervalStripDecay
end Langlands.Global.GeneralLinearResidual
