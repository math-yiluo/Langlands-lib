import Langlands.Analysis.SeveralComplex.ParametricHolomorphy
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Holomorphy of limits and of parametric integrals over a compact interval

* `differentiableOn_of_tendstoUniformlyOn`: a uniform limit, on an open subset of a complex
  normed space, of holomorphic maps with values in a complex Banach space is holomorphic. The
  derivatives form a uniformly Cauchy family on smaller balls by the Cauchy estimate
  `norm_fderiv_le_of_forall_norm_le`, so Mathlib's `hasFDerivAt_of_tendstoUniformlyOn` applies.
* `differentiableOn_intervalIntegral_Icc`: the variant of
  `differentiableOn_intervalIntegral_of_continuousOn` in which the integrand is only required to
  be continuous, and holomorphic in the parameter, for values of the integration variable in
  `[a, b]`; the integrand is extended outside `[a, b]` by `Set.projIcc`.
* `differentiable_update`: inserting a fixed value into one coordinate of `σ → ℂ` is a
  holomorphic map. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Metric Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A uniform limit of holomorphic maps on an open set, with values in a complete space, is
holomorphic. -/
theorem differentiableOn_of_tendstoUniformlyOn [CompleteSpace F] {ι : Type*} {l : Filter ι}
    [l.NeBot] {f : ι → E → F} {g : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) (hfg : TendstoUniformlyOn f g l U) :
    DifferentiableOn ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  set s := ball x (r / 2)
  have hball : ∀ y ∈ s, ball y (r / 2) ⊆ U := fun y hy z hz => hrU (by
    rw [mem_ball] at hy hz ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add hz hy
      _ = r := by ring)
  have hcauchy : UniformCauchySeqOn (fun n => fderiv ℂ (f n)) l s := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    have h1 := (Metric.tendstoUniformlyOn_iff.1 hfg) (ε * r / 16) (by positivity)
    filter_upwards [h1.prod_mk h1] with mn hmn y hy
    apply hεu
    rw [dist_eq_norm]
    have hsub := hball y hy
    have hd : DifferentiableOn ℂ (fun z => f mn.1 z - f mn.2 z) (ball y (r / 2)) :=
      ((hf mn.1).sub (hf mn.2)).mono hsub
    have hM : ∀ z ∈ ball y (r / 2), ‖f mn.1 z - f mn.2 z‖ ≤ ε * r / 8 := by
      intro z hz
      have h1 := hmn.1 z (hsub hz)
      have h2 := hmn.2 z (hsub hz)
      rw [dist_eq_norm] at h1 h2
      calc ‖f mn.1 z - f mn.2 z‖ = ‖(g z - f mn.2 z) - (g z - f mn.1 z)‖ := by congr 1; abel
        _ ≤ ‖g z - f mn.2 z‖ + ‖g z - f mn.1 z‖ := norm_sub_le _ _
        _ ≤ ε * r / 8 := by linarith
    have hest := norm_fderiv_le_of_forall_norm_le (by positivity : 0 < r / 4)
      (by linarith : r / 4 < r / 2) hd hM
    have hderiv : fderiv ℂ (fun z => f mn.1 z - f mn.2 z) y =
        fderiv ℂ (f mn.1) y - fderiv ℂ (f mn.2) y := by
      have hyU : ball y (r / 2) ∈ 𝓝 y := ball_mem_nhds y (by positivity)
      exact fderiv_sub (((hf mn.1).mono hsub).differentiableAt hyU)
        (((hf mn.2).mono hsub).differentiableAt hyU)
    rw [← hderiv]
    calc ‖fderiv ℂ (fun z => f mn.1 z - f mn.2 z) y‖ ≤ ε * r / 8 / (r / 4) := hest
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  have hlim : ∀ y ∈ s, ∃ L, Tendsto (fun n => fderiv ℂ (f n) y) l (𝓝 L) := fun y hy =>
    CompleteSpace.complete (hcauchy.cauchy_map hy)
  choose! g' hg' using hlim
  have hunif : TendstoUniformlyOn (fun n => fderiv ℂ (f n)) g' l s :=
    hcauchy.tendstoUniformlyOn_of_tendsto hg'
  have hxs : x ∈ s := mem_ball_self (by positivity)
  have hsU : s ⊆ U := fun y hy => hrU (ball_subset_ball (by linarith) hy)
  refine (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hunif (fun n y hy => ?_)
    (fun y hy => hfg.tendsto_at (hsU hy)) hxs).differentiableAt.differentiableWithinAt
  exact ((hf n).differentiableAt (hU.mem_nhds (hsU hy))).hasFDerivAt

/-- Holomorphy of a parametric interval integral whose integrand is continuous and holomorphic in
the parameter for values of the integration variable in `[a, b]`. -/
theorem differentiableOn_intervalIntegral_Icc [FiniteDimensional ℂ E] {W : Set E} (hW : IsOpen W) {G : E → ℝ → F}
    {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn (Function.uncurry G) (W ×ˢ Icc a b))
    (hd : ∀ θ ∈ Icc a b, DifferentiableOn ℂ (fun z => G z θ) W) :
    DifferentiableOn ℂ (fun z => ∫ θ in a..b, G z θ) W := by
  set G' : E → ℝ → F := fun z θ => G z (projIcc a b hab θ)
  have hG' : (fun z => ∫ θ in a..b, G' z θ) = fun z => ∫ θ in a..b, G z θ := by
    funext z
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hab] at hθ
    simp only [G', projIcc_of_mem hab hθ]
  rw [← hG']
  refine differentiableOn_intervalIntegral_of_continuousOn hW ?_ (fun θ => hd _ (projIcc a b hab θ).2)
    a b
  have hcont : Continuous fun p : E × ℝ => (p.1, (projIcc a b hab p.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  refine hc.comp hcont.continuousOn fun p hp => ⟨hp.1, (projIcc a b hab p.2).2⟩

/-- Inserting a fixed value in one coordinate is a holomorphic map of `σ → ℂ`. -/
theorem differentiable_update {σ : Type*} [Fintype σ] [DecidableEq σ] (j : σ) (ζ : ℂ) :
    Differentiable ℂ fun z : σ → ℂ => Function.update z j ζ := by
  refine differentiable_pi.2 fun k => ?_
  by_cases hk : k = j
  · subst hk
    simp only [Function.update_self]
    exact differentiable_const _
  · simp only [Function.update_of_ne hk]
    exact differentiable_apply k

end Langlands.Analysis.SeveralComplex.CartanCube
