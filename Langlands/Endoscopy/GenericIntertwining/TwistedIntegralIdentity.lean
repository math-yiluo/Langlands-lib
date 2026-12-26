import Langlands.Analysis.Meromorphic.TwistedIntegralContinuation
import Langlands.Analysis.SeveralComplex.ConvexIntegralDomain

/-! # An identity theorem for exponentially twisted integrals on two regions of convergence

Let `I(s) = ∫ f(x) e^{⟨c(x), s⟩} dμ(x)` for `s ∈ ℂⁿ`, with `⟨c, s⟩ = ∑_k c_k s_k`
(`Langlands.Analysis.Meromorphic.pairingCLM`). Suppose the integral converges absolutely on two
nonempty open sets `C₁, C₂ ⊆ ℂⁿ`, and that for analytic functions `D₁, e₁` and `D₂, e₂` on
`ℂⁿ`, with `D₁, D₂` not identically zero, `D_i(s) I(s) = e_i(s)` holds on `C_i` wherever
`D_i(s) ≠ 0`. Then `D₂ e₁ = D₁ e₂` on all of `ℂⁿ`
(`mul_eq_mul_of_twistedIntegral`).

This is the analytic core of the comparison of two meromorphic continuations of the same
family of intertwining integrals that are given by the integrals on different open sets of
parameters. The proof continues `D₂ I = e₂` from `C₂` to `C₁` along complex lines
(`mul_twistedIntegral_eq_of_isOpen`): the set of absolute convergence is convex
(`Langlands.Analysis.SeveralComplex.convex_setOf_integrable`), `I` is holomorphic on its
interior (`Langlands.Analysis.Meromorphic.differentiableOn_integral_mul_cexp_pairing`), and on
the line through a point `p ∈ C₂` with `D₂(p) ≠ 0` and a point `s ∈ C₁` the one-variable
identity theorem applies on the convex preimage of that interior. Then `D₂ e₁ - D₁ e₂` is an
entire function vanishing on the nonempty open set `{s ∈ C₁ | D₁(s) ≠ 0}`, hence everywhere.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Set Filter Topology MeasureTheory
open Langlands.Analysis.Meromorphic (pairingCLM differentiableOn_integral_mul_cexp_pairing)

/-- An analytic function on a complex normed space that is not identically zero does not
vanish identically on a nonempty open set. -/
theorem exists_mem_ne_zero_of_analyticOnNhd_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {D : E → ℂ} (hD : AnalyticOnNhd ℂ D univ) (hD0 : ∃ s, D s ≠ 0)
    {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty) : ∃ s ∈ U, D s ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨q, hq⟩ := hUne
  have hev : D =ᶠ[𝓝 q] 0 := Filter.mem_of_superset (hU.mem_nhds hq) fun s hs => h s hs
  have hzero := hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ q) hev
  obtain ⟨s, hs⟩ := hD0
  exact hs (hzero (mem_univ s))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- **Continuation of an identity between two regions of convergence.** If
`I(s) = ∫ f(x) e^{⟨c(x), s⟩} dμ(x)` converges absolutely on the open sets `C₁` and `C₂`, with
`C₂` nonempty, and `D(s) I(s) = e(s)` for `s ∈ C₂` with `D(s) ≠ 0`, where `D` and `e` are
analytic on `ℂⁿ` and `D` is not identically zero, then `D(s) I(s) = e(s)` for every `s ∈ C₁`. -/
theorem mul_twistedIntegral_eq_of_isOpen (f : X → ℂ) (c : X → Fin n → ℂ)
    (hc : AEStronglyMeasurable c μ) {C₁ C₂ : Set (Fin n → ℂ)} (hC₁ : IsOpen C₁)
    (hC₂ : IsOpen C₂) (hC₂ne : C₂.Nonempty)
    (hint : ∀ s ∈ C₁ ∪ C₂,
      Integrable (fun x => f x * Complex.exp (pairingCLM n (c x) s)) μ)
    {D e : (Fin n → ℂ) → ℂ} (hD : AnalyticOnNhd ℂ D univ) (hD0 : ∃ s, D s ≠ 0)
    (he : AnalyticOnNhd ℂ e univ)
    (hDe : ∀ s ∈ C₂, D s ≠ 0 →
      D s * ∫ x, f x * Complex.exp (pairingCLM n (c x) s) ∂μ = e s) :
    ∀ s ∈ C₁, D s * ∫ x, f x * Complex.exp (pairingCLM n (c x) s) ∂μ = e s := by
  intro s hs
  set I : (Fin n → ℂ) → ℂ := fun t => ∫ x, f x * Complex.exp (pairingCLM n (c x) t) ∂μ
    with hIdef
  set Dom : Set (Fin n → ℂ) :=
    {t | Integrable (fun x => f x * Complex.exp (pairingCLM n (c x) t)) μ} with hDomdef
  obtain ⟨p, hpC₂, hDp⟩ := exists_mem_ne_zero_of_analyticOnNhd_univ hD hD0 hC₂ hC₂ne
  have hmeas : ∀ t,
      AEStronglyMeasurable (fun x => f x * Complex.exp (pairingCLM n (c x) t)) μ := by
    intro t
    have hp := (hint p (Or.inr hpC₂)).aestronglyMeasurable
    have hlin : AEStronglyMeasurable (fun x => pairingCLM n (c x) (t - p)) μ :=
      ((pairingCLM n).flip (t - p)).continuous.comp_aestronglyMeasurable hc
    refine (hp.mul (Complex.continuous_exp.comp_aestronglyMeasurable hlin)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, map_sub]
    rw [mul_assoc, ← Complex.exp_add, add_sub_cancel]
  have hconv : Convex ℝ Dom :=
    Langlands.Analysis.SeveralComplex.convex_setOf_integrable hmeas fun x =>
      Langlands.Analysis.SeveralComplex.convexOn_norm_mul_cexp_linear (f x)
        (pairingCLM n (c x)).toLinearMap
  have hsub₁ : C₁ ⊆ interior Dom := interior_maximal (fun t ht => hint t (Or.inl ht)) hC₁
  have hsub₂ : C₂ ⊆ interior Dom := interior_maximal (fun t ht => hint t (Or.inr ht)) hC₂
  have hIdiff : DifferentiableOn ℂ I (interior Dom) :=
    differentiableOn_integral_mul_cexp_pairing f c hc isOpen_interior
      fun t ht => interior_subset (s := Dom) ht
  set L : ℂ → (Fin n → ℂ) := fun z => p + z • (s - p) with hLdef
  have hLc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hLa : ∀ z, AnalyticAt ℂ L z := fun z =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  set Z : Set ℂ := L ⁻¹' interior Dom with hZdef
  have hZo : IsOpen Z := isOpen_interior.preimage hLc
  have hZconv : Convex ℝ Z := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hL : L (a • z₁ + b • z₂) = a • L z₁ + b • L z₂ := by
      calc L (a • z₁ + b • z₂)
          = (a + b) • p + (a • (z₁ • (s - p)) + b • (z₂ • (s - p))) := by
            rw [hab, one_smul]
            simp only [hLdef, add_smul, smul_assoc]
        _ = a • L z₁ + b • L z₂ := by
            simp only [hLdef, smul_add, add_smul]
            abel
    change L (a • z₁ + b • z₂) ∈ interior Dom
    rw [hL]
    exact hconv.interior hz₁ hz₂ ha hb hab
  have h0 : (0 : ℂ) ∈ Z := by
    change L 0 ∈ interior Dom
    simpa [hLdef] using hsub₂ hpC₂
  have h1 : (1 : ℂ) ∈ Z := by
    change L 1 ∈ interior Dom
    simpa [hLdef] using hsub₁ hs
  have hIL : AnalyticOnNhd ℂ (fun z => I (L z)) Z :=
    (hIdiff.comp (fun z _ => (hLa z).differentiableAt.differentiableWithinAt)
      (fun z hz => hz)).analyticOnNhd hZo
  set G : ℂ → ℂ := fun z => D (L z) * I (L z) - e (L z) with hGdef
  have hG : AnalyticOnNhd ℂ G Z := fun z hz =>
    (((hD (L z) (mem_univ _)).comp (hLa z)).mul (hIL z hz)).sub
      ((he (L z) (mem_univ _)).comp (hLa z))
  have hDc : Continuous D := continuousOn_univ.mp hD.continuousOn
  have hev : G =ᶠ[𝓝 0] 0 := by
    have hO : IsOpen (C₂ ∩ {t | D t ≠ 0}) := hC₂.inter (isOpen_ne_fun hDc continuous_const)
    have hmem : L ⁻¹' (C₂ ∩ {t | D t ≠ 0}) ∈ 𝓝 (0 : ℂ) :=
      (hO.preimage hLc).mem_nhds (by simpa [hLdef] using And.intro hpC₂ hDp)
    filter_upwards [hmem] with z hz
    simp only [hGdef, Pi.zero_apply, sub_eq_zero]
    exact hDe _ hz.1 hz.2
  have hG1 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hZconv.isPreconnected h0 hev h1
  have hL1 : L 1 = s := by simp [hLdef]
  simpa [hGdef, hL1, sub_eq_zero] using hG1

/-- **Identity of two continuations of a twisted integral.** If
`I(s) = ∫ f(x) e^{⟨c(x), s⟩} dμ(x)` converges absolutely on the nonempty open sets `C₁` and
`C₂`, and for analytic functions `D₁, e₁, D₂, e₂` on `ℂⁿ`, with `D₁` and `D₂` not identically
zero, `D_i(s) I(s) = e_i(s)` for `s ∈ C_i` with `D_i(s) ≠ 0`, then `D₂ e₁ = D₁ e₂` on `ℂⁿ`. -/
theorem mul_eq_mul_of_twistedIntegral (f : X → ℂ) (c : X → Fin n → ℂ)
    (hc : AEStronglyMeasurable c μ) {C₁ C₂ : Set (Fin n → ℂ)} (hC₁ : IsOpen C₁)
    (hC₂ : IsOpen C₂) (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hint : ∀ s ∈ C₁ ∪ C₂,
      Integrable (fun x => f x * Complex.exp (pairingCLM n (c x) s)) μ)
    {D₁ e₁ D₂ e₂ : (Fin n → ℂ) → ℂ} (hD₁ : AnalyticOnNhd ℂ D₁ univ) (hD₁0 : ∃ s, D₁ s ≠ 0)
    (he₁ : AnalyticOnNhd ℂ e₁ univ) (hD₂ : AnalyticOnNhd ℂ D₂ univ) (hD₂0 : ∃ s, D₂ s ≠ 0)
    (he₂ : AnalyticOnNhd ℂ e₂ univ)
    (h₁ : ∀ s ∈ C₁, D₁ s ≠ 0 →
      D₁ s * ∫ x, f x * Complex.exp (pairingCLM n (c x) s) ∂μ = e₁ s)
    (h₂ : ∀ s ∈ C₂, D₂ s ≠ 0 →
      D₂ s * ∫ x, f x * Complex.exp (pairingCLM n (c x) s) ∂μ = e₂ s) :
    ∀ s, D₂ s * e₁ s = D₁ s * e₂ s := by
  have hB := mul_twistedIntegral_eq_of_isOpen f c hc hC₁ hC₂ hC₂ne hint hD₂ hD₂0 he₂ h₂
  obtain ⟨q, hqC₁, hDq⟩ := exists_mem_ne_zero_of_analyticOnNhd_univ hD₁ hD₁0 hC₁ hC₁ne
  set Ψ : (Fin n → ℂ) → ℂ := fun s => D₂ s * e₁ s - D₁ s * e₂ s with hΨdef
  have hΨ : AnalyticOnNhd ℂ Ψ univ := fun s _ =>
    ((hD₂ s (mem_univ _)).mul (he₁ s (mem_univ _))).sub
      ((hD₁ s (mem_univ _)).mul (he₂ s (mem_univ _)))
  have hD₁c : Continuous D₁ := continuousOn_univ.mp hD₁.continuousOn
  have hev : Ψ =ᶠ[𝓝 q] 0 := by
    have hO : IsOpen (C₁ ∩ {t | D₁ t ≠ 0}) := hC₁.inter (isOpen_ne_fun hD₁c continuous_const)
    filter_upwards [hO.mem_nhds ⟨hqC₁, hDq⟩] with t ht
    simp only [hΨdef, Pi.zero_apply]
    rw [← h₁ t ht.1 ht.2, ← hB t ht.1]
    ring
  intro s
  have hs := hΨ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ q) hev (mem_univ s)
  simpa [hΨdef, sub_eq_zero] using hs

end Langlands.Endoscopy.GenericIntertwining
