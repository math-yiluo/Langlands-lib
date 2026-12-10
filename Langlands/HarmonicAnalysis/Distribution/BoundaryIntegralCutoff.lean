import Langlands.HarmonicAnalysis.Distribution.SmoothDistributionLocality
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Cutoff removal of distributional boundary terms -/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis

/-- A smooth cutoff which is zero near zero and eventually one at each
fixed nonzero point as the natural-number parameter tends to infinity. -/
def boundaryCutoffProfile (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * t ^ 2 - 1)

theorem contDiff_boundaryCutoffProfile (n : ℕ) : ContDiff ℝ ∞ (boundaryCutoffProfile n) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)

theorem eventually_boundaryCutoffProfile_eq_one {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ n in atTop, boundaryCutoffProfile n t = 1 := by
  have ht₂ : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / t ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply Real.smoothTransition.one_of_one_le
  have h : 2 < (N : ℝ) * t ^ 2 := (div_lt_iff₀ ht₂).mp hN
  have hle : (N : ℝ) * t ^ 2 ≤ ((n : ℝ) + 1) * t ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn.trans (Nat.le_succ n)) ht₂.le
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens E} {q : E → ℝ}

/-- Multiplication of an open-domain test by the smooth cutoff away from
the zero level of a smooth function. -/
def boundaryCutoffTest (hq : ContDiff ℝ ∞ q) (n : ℕ) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  smoothScalarMultiplierCLM ((contDiff_boundaryCutoffProfile n).comp hq)

theorem tsupport_boundaryCutoffTest_subset (hq : ContDiff ℝ ∞ q)
    (n : ℕ) (f : 𝓓(Ω, ℝ)) :
    tsupport (boundaryCutoffTest hq n f) ⊆ {x | q x ≠ 0} := by
  have hc : Continuous (fun x ↦ ((n : ℝ) + 1) * q x ^ 2) :=
    continuous_const.mul (hq.continuous.pow 2)
  refine (closure_minimal (s := Function.support (boundaryCutoffTest hq n f))
    (t := {x | 1 ≤ ((n : ℝ) + 1) * q x ^ 2}) ?_
    (isClosed_le continuous_const hc)).trans ?_
  · intro x hx
    by_contra hn
    apply (Function.mem_support.mp hx)
    change f x * Real.smoothTransition (((n : ℝ) + 1) * q x ^ 2 - 1) = 0
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge hn)), mul_zero]
  · intro x hx hx₀
    change 1 ≤ ((n : ℝ) + 1) * q x ^ 2 at hx
    norm_num [hx₀] at hx

/-- In a direction where the level function has zero derivative, the
derivative of a cutoff test is the cutoff times the derivative of the test. -/
theorem fderiv_boundaryCutoffTest_of_tangent (hq : ContDiff ℝ ∞ q) (n : ℕ)
    (f : 𝓓(Ω, ℝ)) {x v : E} (hv : fderiv ℝ q x v = 0) :
    fderiv ℝ (boundaryCutoffTest hq n f : E → ℝ) x v =
      boundaryCutoffProfile n (q x) * fderiv ℝ f x v := by
  let c := boundaryCutoffProfile n
  have hc := (contDiff_boundaryCutoffProfile n).differentiable (by simp)
  have hd := hq.differentiable (by simp)
  have hdx : fderiv ℝ (c ∘ q) x v = 0 := by
    rw [fderiv_comp x (hc (q x)) (hd x),
      ContinuousLinearMap.comp_apply, hv, map_zero]
  change fderiv ℝ (fun y ↦ f y * (c ∘ q) y) x v = _
  rw [fderiv_fun_mul (f.contDiff.differentiable (by simp) x)
    ((hc _).comp x (hd _)), add_apply, smul_apply, smul_apply, hdx]
  simp [smul_eq_mul]

/-- A distribution supported on a zero level vanishes if its boundary
integral formula is over measures giving that level zero mass and
the boundary integrands commute with cutting away from the level. -/
theorem eq_zero_of_boundaryIntegrals [FiniteDimensional ℝ E]
    (hq : ContDiff ℝ ∞ q) (D : 𝓓'(Ω, ℂ))
    (hs : Distribution.dsupport D ∩ (Ω : Set E) ⊆ {x | q x = 0})
    {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    (ν : ∀ i, Measure (H i)) (qH : ∀ i, H i → ℝ)
    (hm : ∀ i, Measurable (qH i)) (hν : ∀ i, ∀ᵐ y ∂ν i, qH i y ≠ 0)
    (F : 𝓓(Ω, ℝ) → ∀ i, H i → ℂ)
    (hF : ∀ f i, Integrable (F f i) (ν i))
    (hD : ∀ f, D f = ∑ i, ∫ y, F f i y ∂ν i)
    (hcut : ∀ n f i, F (boundaryCutoffTest hq n f) i =ᵐ[ν i]
      fun y ↦ boundaryCutoffProfile n (qH i y) • F f i y) :
    D = 0 := by
  apply DFunLike.ext
  intro f
  have hz (n : ℕ) : D (boundaryCutoffTest hq n f) = 0 := by
    apply smoothDistribution_isVanishingOn_compl_dsupport D
    intro x hx hxs
    exact tsupport_boundaryCutoffTest_subset hq n f hx
      (hs ⟨hxs, (boundaryCutoffTest hq n f).tsupport_subset hx⟩)
  have hi (i : ι) :
      Tendsto (fun n ↦ ∫ y, F (boundaryCutoffTest hq n f) i y ∂ν i) atTop
        (𝓝 (∫ y, F f i y ∂ν i)) := by
    simp_rw [integral_congr_ae (hcut _ f i)]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖F f i y‖)
      (fun n ↦ ?_) (hF f i).norm (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
    · exact (((contDiff_boundaryCutoffProfile n).continuous.measurable.comp
        (hm i)).aestronglyMeasurable.smul (hF f i).aestronglyMeasurable)
    · unfold boundaryCutoffProfile
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [hν i] with y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_boundaryCutoffProfile_eq_one hy] with n hn
      rw [hn, one_smul]
  have hlim := tendsto_finsetSum Finset.univ fun i _ ↦ hi i
  have hlim' : Tendsto (fun n ↦ D (boundaryCutoffTest hq n f)) atTop (𝓝 (D f)) := by
    simpa only [hD] using hlim
  change D f = 0
  have h : (0 : ℂ) = D f := by simpa only [hz, tendsto_const_nhds_iff] using hlim'
  exact h.symm

end Langlands.HarmonicAnalysis
