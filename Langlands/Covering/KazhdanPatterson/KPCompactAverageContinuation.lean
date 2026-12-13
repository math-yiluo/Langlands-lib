import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyProof
import Langlands.Analysis.CompactHeightAverage

/-! # Continuation of compact averages of a meromorphic family -/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open scoped Manifold

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open private regular_of_uniformDenominator isLocallyUniformHolomorphicAt_of_fraction from
  Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyProof

variable {r : ℕ} {E : Type*} [TopologicalSpace E] {B : Type*} [TopologicalSpace B]
  [CompactSpace B] [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [IsFiniteMeasure μ]
  (w : C(B, ℂ)) {q : B → E} (hq : Continuous q)

include hq in
theorem differentiableOn_compactAverage {W : Set (Fin r → ℂ)} (hW : IsOpen W)
    {H : (Fin r → ℂ) → E → ℂ} (hH : ∀ g, DifferentiableOn ℂ (fun ν => H ν g) W)
    (hc : ∀ ν ∈ W, Continuous (H ν))
    (hb : ∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ W, ∀ g ∈ C, ‖H ν g‖ ≤ M) :
    DifferentiableOn ℂ (fun ν => ∫ k, w k * H ν (q k) ∂μ) W := by
  refine differentiableOn_integral_of_bounded μ (fun ν k => w k * H ν (q k)) hW
    (fun k => (hH (q k)).const_mul _) (fun ν hν =>
      (w.continuous.mul ((hc ν hν).comp hq)).aestronglyMeasurable) ?_
  intro C hCW _
  obtain ⟨M, hM⟩ := hb _ (isCompact_range hq)
  refine ⟨‖w‖ * M, fun ν hν k => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (w.norm_coe_le_norm k) (hM ν (hCW hν) _ (mem_range_self k))
    (norm_nonneg _) (norm_nonneg _)

variable [WeaklyLocallyCompactSpace E] {Φ : (Fin r → ℂ) → E → ℂ} {U : Set (Fin r → ℂ)}

private theorem continuous_extension_locallyUniform (hUd : Dense U)
    (hc : ∀ ν ∈ U, Continuous (Φ ν)) {ν₀ : Fin r → ℂ}
    (h : IsLocallyUniformHolomorphicAt Φ U ν₀) :
    ∃ V : Set (Fin r → ℂ), IsOpen V ∧ ν₀ ∈ V ∧ ∃ H : (Fin r → ℂ) → E → ℂ,
      (∀ ν ∈ V ∩ U, Φ ν = H ν) ∧ (∀ ν ∈ V, Continuous (H ν)) ∧
      (∀ g, DifferentiableOn ℂ (fun ν => H ν g) V) ∧
      (∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ V, ∀ g ∈ C, ‖H ν g‖ ≤ M) := by
  obtain ⟨W, hW, H, hH, hb, he⟩ := h
  have he' : ∀ ν ∈ interior W ∩ U, Φ ν = H ν :=
    fun ν hν => funext (he ν ⟨interior_subset hν.1, hν.2⟩)
  have hd := fun g => (hH g).mono (interior_subset (s := W))
  have hb' : ∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ interior W, ∀ g ∈ C, ‖H ν g‖ ≤ M := by
    intro C hC
    obtain ⟨M, hM⟩ := hb C hC
    exact ⟨M, fun ν hν => hM ν (interior_subset hν)⟩
  refine ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW, H, he', ?_, hd, hb'⟩
  intro ν hν
  refine continuous_of_locallyUniform isOpen_interior hν hd hb' (S := interior W ∩ U)
    (fun z hz => ?_) (hUd.open_subset_closure_inter isOpen_interior hν)
  rw [← he' z hz]
  exact hc z hz.2

variable [Group E] {Γ : Subgroup E}

/-- Common denominators with compact bounds allow compact averages to be continued,
and pointwise analytic normalizations to be passed through these averages. -/
theorem compactAverage_continuation
    (hmer : ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Φ ν g) U)
    (hloc : ∀ ν₀ : Fin r → ℂ,
      ∃ b : (Fin r → ℂ) → ℂ, AnalyticAt ℂ b ν₀ ∧ ¬ b =ᶠ[𝓝 ν₀] 0 ∧
      ∃ W : Set (Fin r → ℂ), IsOpen W ∧ ν₀ ∈ W ∧ DifferentiableOn ℂ b W ∧
      ∃ H : (Fin r → ℂ) → E → ℂ, (∀ g, DifferentiableOn ℂ (fun ν => H ν g) W) ∧
        (∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ W, ∀ g ∈ C, ‖H ν g‖ ≤ M) ∧
        (∀ ν ∈ W, Continuous (H ν) ∧ IsLeftInvariantUnder Γ (H ν)) ∧
        ∀ ν ∈ W ∩ U, ∀ g, b ν * Φ ν g = H ν g)
    {ν₀ : Fin r → ℂ} {a : (Fin r → ℂ) → ℂ} (ha : AnalyticAt ℂ a ν₀)
    {N : E → ℂ} (hN : ∀ g, ∃ H : (Fin r → ℂ) → ℂ, AnalyticAt ℂ H ν₀ ∧ H ν₀ = N g ∧
      ∀ᶠ ν in 𝓝 ν₀, ν ∈ U → a ν * Φ ν g = H ν) :
    Continuous N ∧ (∀ ν ∈ U, Continuous (Φ ν)) ∧ ∀ q : B → E, Continuous q →
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => ∫ k, w k * Φ ν (q k) ∂μ) U ∧
      Tendsto (fun ν => a ν * ∫ k, w k * Φ ν (q k) ∂μ) (𝓝[U] ν₀)
        (𝓝 (∫ k, w k * N (q k) ∂μ)) := by
  have hU := (hmer 1).1
  have hd := (hmer 1).2.1
  have hΦc (g : E) := ((isMeromorphicOn_iff.mp (hmer g)).2.2.1).continuousOn
  have hreg (z) (hz : z ∈ U) : Continuous (Φ z) ∧ IsLocallyUniformHolomorphicAt Φ U z := by
    obtain ⟨b, -, hbne, W, hW, hzW, hb, H, hH, hbound, hprop, hnum⟩ := hloc z
    have h := regular_of_uniformDenominator hW hzW hU hd hz hb hbne hΦc hH hbound hprop hnum
    exact ⟨h.1.1, h.2⟩
  have hc := fun z hz => (hreg z hz).1
  have ht (g : E) : Tendsto (fun ν => a ν * Φ ν g) (𝓝[U] ν₀) (𝓝 (N g)) := by
    obtain ⟨H, hH, he, heq⟩ := hN g
    rw [← he]
    have heq' : (fun ν => a ν * Φ ν g) =ᶠ[𝓝[U] ν₀] H := eventually_nhdsWithin_iff.mpr heq
    exact hH.continuousAt.continuousWithinAt.tendsto.congr' heq'.symm
  have hn : IsLocallyUniformHolomorphicAt (fun ν g => a ν * Φ ν g) U ν₀ := by
    obtain ⟨b, -, hbne, W, hW, hzW, hb, H, hH, hbound, -, hnum⟩ := hloc ν₀
    refine isLocallyUniformHolomorphicAt_of_fraction hW hzW hU hd (Subset.refl _) hb hbne
      hΦc hH hbound hnum ha (q := fun _ => 1) analyticAt_const
      (Eventually.of_forall fun z _ => ⟨one_ne_zero, one_mul _⟩) ?_
    intro g
    exact ⟨‖N g‖ + 1, ((tendsto_order.mp (ht g).norm).2 _ (by linarith)).mono fun _ h => h.le⟩
  obtain ⟨V, hV, h0, G, he, hGc, hG, hGb⟩ := continuous_extension_locallyUniform hd
    (fun z hz => continuous_const.mul (hc z hz)) hn
  have heN : N = G ν₀ := by
    have : NeBot (𝓝[U] ν₀) := mem_closure_iff_nhdsWithin_neBot.mp (hd ν₀)
    funext g
    refine tendsto_nhds_unique (ht g) (((hG g).continuousOn.continuousAt
      (hV.mem_nhds h0)).continuousWithinAt.tendsto.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds h0), self_mem_nhdsWithin] with z hz hz'
    exact congrFun (he z ⟨hz, hz'⟩).symm g
  refine ⟨heN.symm ▸ hGc _ h0, hc, fun q hq => ⟨?_, ?_⟩⟩
  · refine isMeromorphicOn_iff.mpr ⟨hU, hd, ?_, ?_⟩
    · intro z hz
      obtain ⟨T, ho, hzT, F, hF, hFc, hFd, hFb⟩ :=
        continuous_extension_locallyUniform hd hc (hreg z hz).2
      refine ((differentiableOn_compactAverage μ w hq ho hFd hFc hFb).differentiableAt
        (ho.mem_nhds hzT)).differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hzT), self_mem_nhdsWithin]
          with y hy hy'
        rw [hF y ⟨hy, hy'⟩]
      · rw [hF z ⟨hzT, hz⟩]
    · intro z
      obtain ⟨b, -, hbne, W, hW, hzW, hb, H, hH, hbound, hprop, hnum⟩ := hloc z
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hW z hzW
      refine ⟨ball z δ, isOpen_ball, (convex_ball z δ).isConnected
        ⟨z, mem_ball_self hδ⟩, mem_ball_self hδ, b, _, hb.mono hsub, ?_,
        (differentiableOn_compactAverage μ w hq hW hH (fun ν hν => (hprop ν hν).1)
          hbound).mono hsub, ?_⟩
      · by_contra! hzero
        exact hbne (eventually_of_mem (ball_mem_nhds _ hδ) hzero)
      · intro y hy
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with k
        rw [← hnum y ⟨hsub hy.2, hy.1⟩, mul_left_comm]
  · rw [heN]
    refine ((differentiableOn_compactAverage μ w hq hV hG hGc hGb).continuousOn.continuousAt
      (hV.mem_nhds h0)).continuousWithinAt.tendsto.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds h0), self_mem_nhdsWithin] with z hz hz'
    rw [← integral_const_mul, ← he z ⟨hz, hz'⟩]
    apply integral_congr_ae
    filter_upwards with k
    rw [mul_left_comm]
    rfl

end Langlands.KazhdanPatterson
