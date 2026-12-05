import Langlands.Cohomology.ArtinComparison.SmoothComplexLocallyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-! # Contractible neighbourhoods in smooth complex points -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set Topology
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold.Analytic

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In a charted space modelled on a real normed space, every neighbourhood of a point
contains an open contractible neighbourhood of it: the preimage of a small ball under the
chart at the point. -/
theorem ChartedSpace.exists_isOpen_contractibleSpace_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (x : M) {W : Set M}
    (hW : W ∈ 𝓝 x) : ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧ ContractibleSpace N := by
  let e := chartAt E x
  have hT : IsOpen (e '' (e.source ∩ interior W)) := e.isOpen_image_source_inter isOpen_interior
  have hx : e x ∈ e '' (e.source ∩ interior W) :=
    ⟨x, ⟨mem_chart_source E x, mem_interior_iff_mem_nhds.mpr hW⟩, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT (e x) hx
  have htarget : Metric.ball (e x) r ⊆ e.target :=
    hball.trans ((image_mono inter_subset_left).trans e.image_source_eq_target.subset)
  have hsource : e.symm '' Metric.ball (e x) r ⊆ e.source :=
    (image_mono htarget).trans e.symm_image_target_eq_source.subset
  refine ⟨e.symm '' Metric.ball (e x) r,
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball htarget,
    ⟨e x, Metric.mem_ball_self hr, e.left_inv (mem_chart_source E x)⟩, ?_, ?_⟩
  · calc e.symm '' Metric.ball (e x) r ⊆ e.symm '' (e '' (e.source ∩ interior W)) :=
          image_mono hball
      _ = e.source ∩ interior W :=
          e.toPartialEquiv.symm_image_image_of_subset_source inter_subset_left
      _ ⊆ W := inter_subset_right.trans interior_subset
  · have ht : e '' (e.symm '' Metric.ball (e x) r) = Metric.ball (e x) r :=
      e.toPartialEquiv.image_symm_image_of_subset_target htarget
    have := (convex_ball (e x) r).contractibleSpace ⟨e x, Metric.mem_ball_self hr⟩
    exact (e.homeomorphOfImageSubsetSource hsource ht).contractibleSpace

namespace Langlands.Cohomology.ArtinComparison

/-- Every neighbourhood of a point in the complex points of a smooth complex scheme contains
an open contractible neighbourhood of the point. -/
theorem exists_isOpen_contractibleSpace_complexPoints (X : Over (Spec (.of ℂ))) [Smooth X.hom]
    (x : complexPoints X) {W : Set (complexPoints X)} (hW : W ∈ 𝓝 x) :
    ∃ N : Set (complexPoints X), IsOpen N ∧ x ∈ N ∧ N ⊆ W ∧ ContractibleSpace N := by
  obtain ⟨V, n, hV, hx, hn⟩ :=
    exists_affineOpen_smoothOfRelativeDimension X (x.left (IsLocalRing.closedPoint ℂ))
  let Y := openOver ℂ X V
  have : IsAffine Y.left := hV
  have : IsOpenImmersion (openOverι ℂ X V).left := inferInstanceAs (IsOpenImmersion V.ι)
  let j : complexPoints Y → complexPoints X := (schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ X V)
  have hj : IsOpenEmbedding j := isOpenEmbedding_schemePointMap ℂ ℂ (openOverι ℂ X V)
  have hr := (range_subset_open_iff_closedPoint ℂ X ℂ V x).mpr hx
  let y : complexPoints Y := openPointLift ℂ X ℂ V x hr
  have hy : j y = x := openPointMap_lift ℂ X ℂ V x hr
  have hpre : j ⁻¹' W ∈ 𝓝 y :=
    hj.continuous.continuousAt.preimage_mem_nhds (hy.symm ▸ hW)
  have hC : ∀ W' ∈ 𝓝 y, ∃ N : Set (complexPoints Y), IsOpen N ∧ y ∈ N ∧ N ⊆ W' ∧
      ContractibleSpace N := by
    change ∀ W' ∈ @nhds (RingPoint ℂ Y ℂ) (schemePointTopology ℂ Y ℂ) y,
      ∃ N : Set (RingPoint ℂ Y ℂ), @IsOpen _ (schemePointTopology ℂ Y ℂ) N ∧ y ∈ N ∧
        N ⊆ W' ∧ @ContractibleSpace N (@instTopologicalSpaceSubtype _ _ (schemePointTopology ℂ Y ℂ))
    rw [schemePointTopology_eq_affine]
    let := smoothAffineChartedSpace ℂ Y n hn
    intro W' hW'
    exact ChartedSpace.exists_isOpen_contractibleSpace_subset (E := Fin n → ℂ)
      (M := RingPoint ℂ Y ℂ) (show RingPoint ℂ Y ℂ from y) hW'
  obtain ⟨N, hNo, hyN, hNW, hNc⟩ := hC _ hpre
  refine ⟨j '' N, hj.isOpenMap N hNo, ⟨y, hyN, hy⟩, image_subset_iff.mpr hNW, ?_⟩
  exact (hj.isEmbedding.homeomorphImage N).symm.contractibleSpace

end Langlands.Cohomology.ArtinComparison
