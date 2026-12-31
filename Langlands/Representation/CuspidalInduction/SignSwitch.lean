import Langlands.Representation.CuspidalInduction.SignPanel
import Langlands.Representation.CuspidalInduction.EndpointSpan

/-! The normal switch on the actual grid. The rank and supported
segment imply the affine-span test directly on the sign cell. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional
open Langlands.GroupScheme.RealTorusSpace

open scoped RealInnerProductSpace
open CutSpace
variable {L : List ℝ≥0} {x y z : D.Apartment} {w : TranslationSpace D.i}

theorem standard_span (hz : 0 ∈ L) {R : Set D.ReducedBuilding} :
    letI := h.metric
    CutSpace.rank (cuts D L) y = (strata h hz).dim R →
    ∀ p, seg D (D.apartmentMap y) (D.apartmentMap p) ⊆ R →
      p ∈ affineSpan ℝ (facet (cuts D L) y) := by
  let _ := h.metric
  intro rank p path
  obtain ⟨v,hv⟩ := exists_general D (vectorSpan ℝ (facet (cuts D L) y))
  let C : Frame D L := ⟨1,y,v,hv⟩
  have chart (q) : C.chartAt q = D.apartmentMap q := one_smul _ _
  have mem : C.chartAt C.a ∈ R := by
    change C.chartAt y ∈ R
    rw [chart]
    apply path
    rw [seg_line h]
    exact ⟨0,⟨le_rfl,zero_le_one⟩,(portions h).start _ _⟩
  have high : grade D L (C.chartAt C.a) = (strata h hz).dim R :=
    (grade_chart h hz C.g C.a).trans rank
  apply C.end_of_segment h hz p (S := R) ⟨_,mem,high,rfl⟩
  rw [chart,chart]
  exact path

set_option maxHeartbeats 1200000 in
theorem sign_switch (hz : 0 ∈ L)
    (ac : CutSpace.Across (cuts D L) y z w x)
    (wy : w ∈ vectorSpan ℝ (facet (cuts D L) y)) (wz : w ∈ vectorSpan ℝ (facet (cuts D L) z))
    {R : Set D.ReducedBuilding} (inv : ∀ g : rationalPoints G, ∀ t ∈ R, g • t ∈ R) :
    letI := h.metric
    CutSpace.rank (cuts D L) y = (strata h hz).dim R →
    ∀ m ∈ positive D.i w ⊓ (Z h).moyPrasadPlus z 0,
    m ∉ positive D.i w ⊓ (Z h).moyPrasadPlus y 0 →
    seg D (m • D.apartmentMap y) (D.apartmentMap y) ⊆ R →
    Switch (positive D.i w ⊓ (Z h).moyPrasadPlus z 0)
      (positive D.i (-w) ⊓ (Z h).moyPrasadPlus y 0) m := by
  let _ := h.metric
  intro rank m hm small path
  let H := panelOf h hz ac wy wz
  obtain ⟨dim,hy,ortho⟩ := panel_tests h hz ac wy wz
  have outgoing := Connected.side_identity h.data H.hx H.wall' H.near H.inside' H.dir' H.forth
    (strict_order h.data z 0 w)
  have incoming := Connected.side_identity h.data H.hx H.wall H.near H.inside
    ((vectorSpan ℝ H.H).neg_mem H.dir) H.back (strict_order h.data y 0 (-w))
  have groups := Connected.group_at_wall h.data h.tr (H.wall H.hx) H.inside H.dir incoming outgoing
    (h.data.normalizes_opposite w) (RootMotion.separate (P := D) w) (strict_order h.data y 0 w)
  have face : H.x ∈ facetClosure D.affineRoots y := by simpa using H.inside _ (H.wall H.hx)
  refine Connected.wall_step h.data h.tr H.wall dim H.hx H.near hy face H.dir ortho groups
    (portions h) (line_smul h) inv ?_ m hm small path
  intro p _ supported
  exact in_foot_span (cut_near h _ _) ac.left (standard_span h hz rank p supported)

end CuspidalInduction.RootMotion.Actual
