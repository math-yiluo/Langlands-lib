import Langlands.Analysis.SeveralComplex.LineDerivative
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Smoothness, the identity theorem and a Wronskian criterion for entire functions

For a holomorphic function `f : E → ℂ` on a finite-dimensional complex normed space `E`:
`f` is `C^n` for every `n`; if `f` vanishes near one point it vanishes everywhere, so the
set where a nonzero `f` does not vanish is dense; and if `f x₀ ≠ 0` and the Wronskian
`f · Dg - g · Df` of `f` and a second holomorphic function `g` vanishes, then `g` is a
constant multiple of `f`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex

open Metric Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A holomorphic function on a finite-dimensional complex space is `C^n` for every `n`. -/
theorem contDiff_of_differentiable [FiniteDimensional ℂ E] {f : E → ℂ}
    (hf : Differentiable ℂ f) (n : ℕ) : ContDiff ℂ n f := by
  induction n generalizing f with
  | zero => exact contDiff_zero.2 hf.continuous
  | succ n ih =>
    have h : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [h, contDiff_succ_iff_fderiv_apply]
    refine ⟨hf, fun h => absurd h (by simp), fun y => ih ?_⟩
    have hd := differentiableOn_fderiv_apply isOpen_univ hf.differentiableOn y
    exact fun x => (hd x (mem_univ x)).differentiableAt (isOpen_univ.mem_nhds (mem_univ x))

/-- **Identity theorem.** A holomorphic map on `E` that vanishes on a neighbourhood of one
point vanishes everywhere. -/
theorem eq_zero_of_eventuallyEq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : E → F} (hf : Differentiable ℂ f) {c : E} (hc : f =ᶠ[𝓝 c] 0) :
    f = 0 := by
  funext x
  have hl : Differentiable ℂ (fun t : ℂ => c + t • (x - c)) :=
    (differentiable_id.smul_const (x - c)).const_add c
  have hg : Differentiable ℂ (fun t : ℂ => f (c + t • (x - c))) := hf.comp hl
  have ht : Tendsto (fun t : ℂ => c + t • (x - c)) (𝓝 0) (𝓝 c) := by
    have := hl.continuous.tendsto (0 : ℂ)
    simpa using this
  have hg0 : (fun t : ℂ => f (c + t • (x - c))) =ᶠ[𝓝 0] 0 := ht.eventually hc
  have := (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ 0) hg0 (mem_univ 1)
  simpa using this

/-- The nonvanishing locus of a nonzero holomorphic function is dense. -/
theorem dense_ne_zero {f : E → ℂ} (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    Dense {x | f x ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨c, hc⟩
  by_contra h
  apply hf0
  apply eq_zero_of_eventuallyEq_zero hf (c := c)
  filter_upwards [hU.mem_nhds hc] with y hy
  by_contra hne
  exact h ⟨y, hy, hne⟩

/-- A continuous function whose product with a nonzero holomorphic function vanishes is zero. -/
theorem eq_zero_of_mul_eq_zero {p : E → ℂ} (hp : Differentiable ℂ p) (hp0 : p ≠ 0)
    {g : E → ℂ} (hg : Continuous g) (h : ∀ x, p x * g x = 0) : g = 0 :=
  hg.ext_on (dense_ne_zero hp hp0) continuous_const
    (fun x hx => (mul_eq_zero.1 (h x)).resolve_left hx)

/-- **Wronskian criterion.** If `f x₀ ≠ 0` and `f · Dg = g · Df` everywhere, then
`f x₀ • g = g x₀ • f`. -/
theorem mul_eq_mul_of_wronskian_eq_zero {f g : E → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {x₀ : E} (hx₀ : f x₀ ≠ 0)
    (hw : ∀ x v, f x * fderiv ℂ g x v = g x * fderiv ℂ f x v) (x : E) :
    f x₀ * g x = g x₀ * f x := by
  set Q : E → ℂ := fun x => f x₀ * g x - g x₀ * f x with hQ
  have hQd : Differentiable ℂ Q := (hg.const_mul _).sub (hf.const_mul _)
  suffices hQ0 : Q = 0 by
    have := congrFun hQ0 x
    simpa [Q, sub_eq_zero] using this
  apply eq_zero_of_eventuallyEq_zero hQd (c := x₀)
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ball x₀ r ⊆ {x | f x ≠ 0} :=
    Metric.isOpen_iff.1 (isOpen_ne_fun hf.continuous continuous_const) x₀ hx₀
  have hq : ∀ y ∈ ball x₀ r, HasFDerivAt (fun x => Q x * (f x)⁻¹) (0 : E →L[ℂ] ℂ) y := by
    intro y hy
    have hfy : f y ≠ 0 := hball hy
    have h1 : HasFDerivAt Q (f x₀ • fderiv ℂ g y - g x₀ • fderiv ℂ f y) y :=
      ((hg y).hasFDerivAt.const_mul (f x₀)).sub ((hf y).hasFDerivAt.const_mul (g x₀))
    have h2 := (hasDerivAt_inv hfy).comp_hasFDerivAt y (hf y).hasFDerivAt
    refine (h1.mul h2).congr_fderiv ?_
    ext v
    have hwv := hw y v
    simp only [zero_apply, add_apply, smul_apply, sub_apply, smul_eq_mul, Q,
      Function.comp_apply]
    field_simp
    linear_combination (f x₀) * hwv
  have hconst : ∀ y ∈ ball x₀ r, Q y * (f y)⁻¹ = Q x₀ * (f x₀)⁻¹ := fun y hy =>
    isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x₀ r).isPreconnected
      (fun y hy => (hq y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hq y hy).fderiv) hy (mem_ball_self hr)
  filter_upwards [ball_mem_nhds x₀ hr] with y hy
  have h := hconst y hy
  have hfy : f y ≠ 0 := hball hy
  simp only [Q, mul_comm (f x₀) (g x₀), sub_self, zero_mul] at h
  simpa [hfy] using h

end Langlands.Analysis.SeveralComplex
