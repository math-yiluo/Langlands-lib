import Langlands.Covering.InfiniteCoverPlotStatement
import Langlands.Covering.CentralCoverUniformGrowthClosed

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Filter Topology
open scoped CategoryTheory.MonObj Manifold ContDiff
namespace Langlands.Covering.CentralCover
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open private exists_contMDiff_eventuallyEq from Langlands.Covering.CentralCoverUniformGrowthClosed

private theorem descend_germ {H Γ V : Type} [TopologicalSpace H] [T2Space H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V H] [IsManifold 𝓘(ℝ, V) ∞ H] [TopologicalSpace Γ] [One Γ]
    (p : Γ → H) (hp : IsLocalHomeomorph p) :
    letI : ChartedSpace V Γ := hp.liftedChartedSpace
    ∀ f : Γ → ℂ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f →
      ∃ g : H → ℂ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g ∧
        ∀ᶠ x in 𝓝 (1 : Γ), f x = g (p x) := by
  let : ChartedSpace V Γ := hp.liftedChartedSpace
  intro f hf
  let I := 𝓘(ℝ, V)
  obtain ⟨e, he, hpe⟩ := hp (1 : Γ)
  have hs' : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (f ∘ e.symm) e.target := by
    intro y hy
    have hy' : ContMDiffAt I I ∞ (e.symm : _ → Γ) y := by
      apply (hp.contMDiffAt_liftedChartedSpace_iff I I (e.continuousAt_symm hy)).mpr
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      exact (congrFun hpe _).trans (e.right_inv hz)
    exact ((hf _).comp y hy').contMDiffWithinAt
  obtain ⟨g, hg, heq⟩ := exists_contMDiff_eventuallyEq e.open_target (e.map_source he) hs'
  refine ⟨g, hg, ?_⟩
  have ht := hp.continuous.tendsto' (1 : Γ) (e 1) (congrFun hpe 1)
  filter_upwards [ht.eventually heq, e.open_source.mem_nhds he] with x hx hx'
  rw [hx, Function.comp_apply, congrFun hpe x, e.left_inv hx']

private theorem descend_atlas {H Γ V : Type} [TopologicalSpace H] [T2Space H] [Group H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V H] [LieGroup 𝓘(ℝ, V) ∞ H] [TopologicalSpace Γ] [Group Γ]
    [IsTopologicalGroup Γ] (p : Γ →* H) (hp : IsLocalHomeomorph p)
    (S : Submodule ℂ (H → ℂ)) (hs : ∀ g : H → ℂ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g → g ∈ S) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (_ : ChartedSpace V Γ),
      LieGroup 𝓘(ℝ, V) ∞ Γ ∧
      ∀ f : Γ → ℂ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f →
        ∃ h : S, ∀ᶠ x in 𝓝 (1 : Γ), f x = h.val (p x) := by
  let : ChartedSpace V Γ := hp.liftedChartedSpace
  refine ⟨V, inferInstance, inferInstance, inferInstance,
    hp.liftedChartedSpace, p.lieGroup_liftedChartedSpace hp 𝓘(ℝ, V), ?_⟩
  intro f hf
  obtain ⟨g, hg, heq⟩ := descend_germ (V := V) p hp f hf
  exact ⟨⟨g, hs g hg⟩, heq⟩

/-- Descend through one chart at the identity and extend the resulting germ smoothly. -/
theorem infiniteCoverPlot : InfiniteCoverPlotStatement := by
  intro F _ _ G _ d hs Γ _ _ _ p hp
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  have := smoothLieGroup F G hs
  exact descend_atlas (H := InfiniteAdelicGroupPoints F G) (V := smoothModel F d) p hp
    (Langlands.Automorphic.GroupSchemeFunctions.InfinitePlotSmoothFunctions F G)
    (fun g => (isPlotSmooth_iff_contMDiff F G hs g).mpr)

end Langlands.Covering.CentralCover
