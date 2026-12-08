import Langlands.Analysis.ManifoldChartDistribution
import Langlands.HarmonicAnalysis.Distribution.RealMatrixConjugationDerivative
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Differentiating a local family of test functions under a distribution -/

noncomputable section

open Set Filter Function TopologicalSpace Langlands.HarmonicAnalysis
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false

namespace Langlands.Analysis.ManifoldTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (x : M) {K : Compacts E} (hK : (K : Set E) ⊆ (extChartAt I x).target)

local notation "e" => extChartAt I x

variable {r : ℝ} (hr : 0 < r)

private def timeCutoff : ContDiffBump (0 : ℝ) :=
  ⟨r / 2, r, by positivity, by linarith⟩

/-- Write a time family in the extended chart, cut off in time, and extend by zero
outside the chart target. The time cutoff is one on the ball of radius `r / 2`. -/
def cutoffChartTimeFamily (F : ℝ × M → ℂ) (p : ℝ × E) : ℂ :=
  (e).target.indicator (fun y ↦ (timeCutoff hr p.1 : ℝ) • F (p.1, (e).symm y)) p.2

section ChartFamily

variable (F : ℝ × M → ℂ)
  (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ F)
  (hs : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ p ∉ (extChartAt I x).symm '' (K : Set E), F (t, p) = 0)

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
include hK hs in
private theorem chartFamily_eq_zero (t : ℝ) (y : E) (hy : y ∉ (K : Set E)) :
    cutoffChartTimeFamily I x hr F (t, y) = 0 := by
  by_cases hyt : y ∈ (e).target
  · rw [cutoffChartTimeFamily, indicator_of_mem hyt]
    by_cases ht : t ∈ Metric.ball (0 : ℝ) r
    · have hp : (e).symm y ∉ (e).symm '' (K : Set E) := by
        rintro ⟨z, hz, heq⟩
        apply hy
        have hzy : z = y := by
          simpa only [(e).right_inv (hK hz), (e).right_inv hyt] using congrArg e heq
        rwa [← hzy]
      have hzero : F (t, (e).symm y) = 0 := by
        apply hs t ht
        exact hp
      change (timeCutoff hr t : ℝ) • F (t, (e).symm y) = 0
      rw [hzero, smul_zero]
    · have hb : (timeCutoff hr) t = 0 := by
        have h : t ∉ Function.support (timeCutoff hr : ℝ → ℝ) := by
          rw [ContDiffBump.support_eq]
          exact ht
        exact notMem_support.mp h
      change (timeCutoff hr t : ℝ) • F (t, (e).symm y) = 0
      rw [hb, zero_smul]
  · exact indicator_of_notMem hyt _

omit [T2Space M] in
include hK hF hs in
private theorem contDiff_chartFamily : ContDiff ℝ ∞ (cutoffChartTimeFamily I x hr F) := by
  let U := (Prod.snd : ℝ × E → E) ⁻¹' (e).target
  have hU : IsOpen U := (isOpen_extChartAt_target (I := I) x).preimage continuous_snd
  have ha : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × E → ℝ) U :=
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × E → ℝ)).contMDiff.contMDiffOn
  have hb : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ ((e).symm ∘ Prod.snd : ℝ × E → M) U :=
    (contMDiffOn_extChartAt_symm (I := I) x).comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × E → E)).contMDiff.contMDiffOn (fun _ hp ↦ hp)
  have h : ContDiffOn ℝ ∞ (cutoffChartTimeFamily I x hr F) U := by
    have hc : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ F (p.1, (e).symm p.2)) U :=
      (hF.contMDiffOn.comp (t := Set.univ) (ha.prodMk hb) (mapsTo_univ _ _)).contDiffOn
    have hcut : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (timeCutoff hr) p.1) U :=
      ((timeCutoff hr).contDiff.comp
        (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × E → ℝ))).contDiffOn
    have hm := hcut.smul hc
    exact hm.congr (fun p hp ↦ indicator_of_mem (show p.2 ∈ (e).target from hp) _)
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ U
  · exact h.contDiffAt (hU.mem_nhds hp)
  · have hpK : p.2 ∉ (K : Set E) := fun hmem ↦ hp (hK hmem)
    have hv : ∀ᶠ q : ℝ × E in 𝓝 p, q.2 ∉ (K : Set E) :=
      ((K.isCompact.isClosed.isOpen_compl).preimage continuous_snd).mem_nhds hpK
    have hzero : ContDiffAt ℝ ∞ (fun _ : ℝ × E ↦ (0 : ℂ)) p := contDiffAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [hv] with q hq
    obtain ⟨t, y⟩ := q
    exact chartFamily_eq_zero I x hK hr F hs t y hq

private def smallTime : Opens ℝ := ⟨Metric.ball (0 : ℝ) (r / 2), Metric.isOpen_ball⟩

include hr in
private theorem mem_smallTime_zero : (0 : ℝ) ∈ smallTime (r := r) :=
  Metric.mem_ball_self (by positivity)

include hr in
private theorem smallTime_subset (t : ℝ) (ht : t ∈ smallTime (r := r)) :
    t ∈ Metric.ball (0 : ℝ) r :=
  Metric.ball_subset_ball (by linarith) ht

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private theorem chartFamily_apply_in_chart (t : ℝ) (ht : t ∈ smallTime (r := r))
    (p : M) (hp : p ∈ (e).source) :
    cutoffChartTimeFamily I x hr F (t, e p) = F (t, p) := by
  have hb : (timeCutoff hr) t = 1 :=
    (timeCutoff hr).one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  rw [cutoffChartTimeFamily, indicator_of_mem ((e).map_source hp), (e).left_inv hp, hb, one_smul]

end ChartFamily

variable [FiniteDimensional ℝ E] [SecondCountableTopology M]
  {T : ManifoldTestFunction I M →ₗ[ℂ] ℂ}
  (F : ℝ → ManifoldTestFunction I M)
  (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × M ↦ (F p.1 : M → ℂ) p.2))
  (hs : ∀ t ∈ Metric.ball (0 : ℝ) r,
    tsupport (F t : M → ℂ) ⊆ (extChartAt I x).symm '' (K : Set E))

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] in
include hK hF hr hs in
/-- A distribution that is constant on a jointly smooth family of tests with common
compact chart support for small time annihilates the pointwise derivative family at zero. -/
theorem IsDistribution.exists_derivativeTest_of_constant (hT : IsDistribution T)
    (hconst : ∀ t ∈ Metric.ball (0 : ℝ) r, T (F t) = T (F 0)) :
    ∃ df : ManifoldTestFunction I M, T df = 0 ∧
      ∀ p : M, HasDerivAt (fun t ↦ (F t : M → ℂ) p) ((df : M → ℂ) p) 0 := by
  let g (p : ℝ × M) : ℂ := (F p.1 : M → ℂ) p.2
  have hg (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) r) (p : M)
      (hp : p ∉ (e).symm '' (K : Set E)) : g (t, p) = 0 := by
    have hs' : tsupport (F t : M → ℂ) ⊆ (e).symm '' (K : Set E) := by
      apply hs t ht
    have hp' : p ∉ tsupport (F t : M → ℂ) := fun h ↦ hp (hs' h)
    exact image_eq_zero_of_notMem_tsupport (f := (F t : M → ℂ)) hp'
  let A := cutoffChartTimeFamily I x hr g
  have hA : ContDiff ℝ ∞ A := contDiff_chartFamily I x hK hr g hF hg
  let s := smallTime (r := r)
  have h0 : (0 : ℝ) ∈ s := mem_smallTime_zero hr
  have hz : ∀ t ∈ s, ∀ y ∉ K, A (t, y) = 0 :=
    fun t _ y hy ↦ chartFamily_eq_zero I x hK hr g hg t y hy
  let d := compactTestTimeDerivative hA h0 hz
  let T' : 𝓓_{K}(E, ℂ) →L[ℝ] ℂ := (hT.chartFixedSupportCLM I x hK).restrictScalars ℝ
  have hto (t : s) : ofChartTest I x K hK (compactTestFamily hA hz t) = F t := by
    apply Subtype.ext
    funext p
    rw [ofChartTest_apply]
    by_cases hp : p ∈ (e).source
    · rw [indicator_of_mem hp, comp_apply, compactTestFamily_apply]
      exact chartFamily_apply_in_chart I x hr g t t.property p hp
    · rw [indicator_of_notMem hp]
      symm
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have ht : (t : ℝ) ∈ Metric.ball (0 : ℝ) r := smallTime_subset hr t t.property
      obtain ⟨y, hy, rfl⟩ := hs t ht hmem
      exact hp ((e).map_target (hK hy))
  have hzero : T' d = 0 :=
    eval_compactTestTimeDerivative_of_constant hA h0 hz T' fun t ↦ by
      change T (ofChartTest I x K hK (compactTestFamily hA hz t)) =
        T (ofChartTest I x K hK (compactTestFamily hA hz ⟨0, h0⟩))
      rw [hto, hto]
      have ht : (t : ℝ) ∈ Metric.ball (0 : ℝ) r := smallTime_subset hr t t.property
      exact hconst t ht
  refine ⟨ofChartTest I x K hK d, hzero, fun p ↦ ?_⟩
  rw [ofChartTest_apply]
  by_cases hp : p ∈ (e).source
  · rw [indicator_of_mem hp, comp_apply, compactTestTimeDerivative_apply]
    have hc : HasDerivAt (fun t : ℝ ↦ (t, e p)) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (e p))
    have hd := ((hA.differentiable (by simp) (0, e p)).hasFDerivAt.comp_hasDerivAt 0 hc)
    have he : (fun t ↦ A (t, e p)) =ᶠ[𝓝 0] fun t ↦ (F t : M → ℂ) p := by
      filter_upwards [s.isOpen.mem_nhds h0] with t ht
      exact chartFamily_apply_in_chart I x hr g t ht p hp
    exact hd.congr_of_eventuallyEq he.symm
  · rw [indicator_of_notMem hp]
    have he : (fun t ↦ (F t : M → ℂ) p) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
      filter_upwards [s.isOpen.mem_nhds h0] with t ht
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      obtain ⟨y, hy, rfl⟩ := hs t (smallTime_subset hr t ht) hm
      exact hp ((e).map_target (hK hy))
    exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq he

end Langlands.Analysis.ManifoldTestFunction
