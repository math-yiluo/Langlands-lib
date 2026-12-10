import Langlands.Cohomology.ArtinComparison.ComplexAffineOpenCircleIntegral
import Langlands.Analysis.Complex.PuncturedPlaneRegularPart

/-! # Regular parts in one coordinate of an affine open are holomorphic

Let `W` be an affine open of a complex scheme `X` with polynomial coordinates `c` as in
`Langlands.Cohomology.ArtinComparison.ComplexAffineOpenNormalForm`, and `subst x ζ` a point of `W`
whose coordinates are those of `x ∈ W(ℂ)` with `c κ` replaced by `ζ`. If `x ∈ W(ℂ)` and `f` is
holomorphic at the points `subst x ζ`, `ζ ≠ 0`, the function `ζ ↦ f (subst x ζ)` is holomorphic
on `ℂ \ {0}`. If `x₀ ∈ W(ℂ)` and this holds for all `x` near `x₀`, the regular part
(`Langlands.ComplexAnalysis.RegularPart.regPart`) of `ζ ↦ f (subst x ζ)` evaluated at `c x κ` is
holomorphic in `x` at `x₀`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology Metric Set
open Langlands.ComplexAnalysis.RegularPart
open scoped Real

namespace Langlands.Cohomology.ArtinComparison

theorem differentiableAt_update_right {ι : Type} [Fintype ι] [DecidableEq ι] (κ : ι)
    (v : ι → ℂ) (ζ : ℂ) : DifferentiableAt ℂ (fun ζ : ℂ => Function.update v κ ζ) ζ := by
  refine differentiableAt_pi.2 fun j => ?_
  by_cases hj : j = κ
  · subst hj
    simp only [Function.update_self]
    exact differentiableAt_id
  · simp only [Function.update_of_ne hj]
    exact differentiableAt_const _

variable {X : Over (Spec (.of ℂ))} {W : X.left.Opens} {ι : Type} [Fintype ι] [DecidableEq ι]
  {c : complexPoints X → ι → ℂ}

/-- For `x ∈ W(ℂ)`, a function holomorphic at `subst x ζ₀` is complex differentiable in `ζ` at
`ζ₀` along the substitution `ζ ↦ subst x ζ` of one polynomial coordinate. -/
theorem differentiableAt_comp_subst (hW : IsAffineOpen W)
    (hpoly : ∀ g : Γ(X.left, W), ∃ P : MvPolynomial ι ℂ, ∀ x ∈ complexZariskiOpen X W,
      complexLocalValue X W g x = MvPolynomial.eval (c x) P)
    (κ : ι) {subst : complexPoints X → ℂ → complexPoints X}
    (hsW : ∀ x ∈ complexZariskiOpen X W, ∀ ζ, subst x ζ ∈ complexZariskiOpen X W)
    (hsc : ∀ x ∈ complexZariskiOpen X W, ∀ ζ, c (subst x ζ) = Function.update (c x) κ ζ)
    {f : complexPoints X → ℂ} {x : complexPoints X} (hx : x ∈ complexZariskiOpen X W) {ζ₀ : ℂ}
    (hf : IsComplexAnalyticAt f (subst x ζ₀)) :
    DifferentiableAt ℂ (fun ζ => f (subst x ζ)) ζ₀ := by
  obtain ⟨G, ε, hε, hG, hfG⟩ := exists_analyticOnNhd_ball_coords hW hpoly (hsW x hx ζ₀) hf
  have hG₀ : DifferentiableAt ℂ G (Function.update (c x) κ ζ₀) := by
    rw [← hsc x hx ζ₀]
    exact (hG _ (mem_ball_self hε)).differentiableAt
  refine (hG₀.comp ζ₀ (differentiableAt_update_right κ (c x) ζ₀)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds ζ₀ hε] with ζ hζ
  have hd : dist (c (subst x ζ)) (c (subst x ζ₀)) < ε := by
    rw [hsc x hx ζ, hsc x hx ζ₀]
    exact dist_update_update_lt (by simpa using hε) (mem_ball.1 hζ)
  rw [hfG _ (hsW x hx ζ) hd, hsc x hx ζ]
  rfl

/-- **Holomorphy of regular parts in a coordinate.** If `x₀ ∈ W(ℂ)` and `f` is holomorphic at the
points `subst x ζ`, `ζ ≠ 0`, for all `x` near `x₀`, then `x ↦ regPart (ζ ↦ f (subst x ζ)) (c x κ)` is
holomorphic at `x₀`. -/
theorem isComplexAnalyticAt_regPart_coords (hW : IsAffineOpen W)
    (hpoly : ∀ g : Γ(X.left, W), ∃ P : MvPolynomial ι ℂ, ∀ x ∈ complexZariskiOpen X W,
      complexLocalValue X W g x = MvPolynomial.eval (c x) P)
    (hcoord : ∀ j, ∃ s : Γ(X.left, W), ∀ x ∈ complexZariskiOpen X W,
      c x j = complexLocalValue X W s x)
    (κ : ι) {subst : complexPoints X → ℂ → complexPoints X}
    (hsW : ∀ x ∈ complexZariskiOpen X W, ∀ ζ, subst x ζ ∈ complexZariskiOpen X W)
    (hsc : ∀ x ∈ complexZariskiOpen X W, ∀ ζ, c (subst x ζ) = Function.update (c x) κ ζ)
    {f : complexPoints X → ℂ} {x₀ : complexPoints X} (hx₀ : x₀ ∈ complexZariskiOpen X W)
    (hf : ∀ᶠ x in 𝓝 x₀, ∀ ζ : ℂ, ζ ≠ 0 → IsComplexAnalyticAt f (subst x ζ)) :
    IsComplexAnalyticAt (fun x => regPart (fun ζ => f (subst x ζ)) (c x κ)) x₀ := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖c x₀ κ‖ + 1 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hx₀R : ‖c x₀ κ‖ < R := by rw [hRdef]; linarith
  have hI := isComplexAnalyticAt_circleIntegral_coords hW hpoly hcoord κ hsW hsc hx₀ hR
    hx₀R.ne (f := f) fun ζ hζ => hf.self_of_nhds ζ (mem_compl_zero_of_mem_sphere hR hζ)
  have hI' := hI.comp (H := fun z => (2 * π * Complex.I : ℂ)⁻¹ * z)
    (analyticAt_const.mul analyticAt_id)
  refine hI'.congr ?_
  have hcont : ContinuousAt (fun x => c x κ) x₀ :=
    (continuous_apply κ).continuousAt.comp (continuousAt_coords hcoord hx₀)
  filter_upwards [hf, (complexZariskiOpen X W).isOpen.mem_nhds hx₀,
    hcont.norm.eventually_lt continuousAt_const hx₀R] with x hfx hxW hxR
  have hφ : DifferentiableOn ℂ (fun ζ => f (subst x ζ)) {0}ᶜ := fun ζ hζ =>
    (differentiableAt_comp_subst hW hpoly κ hsW hsc hxW (hfx ζ hζ)).differentiableWithinAt
  rw [regPart_eq_regPartR hφ hxR]
  rfl

end Langlands.Cohomology.ArtinComparison
