import Langlands.Representation.CuspidalInduction.CommonSpan

/-! Metric comparison in two apartments agreeing on a top cell,
using contraction toward the chosen point in the open cell. -/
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
variable {L : List ℝ≥0}
namespace Frame
variable (C B : Frame D L)


open AffineMap

include h in
theorem near_along {y : D.Apartment} (hy : y ∈ C.plane) :
    ∀ᶠ t : ℝ in 𝓝 0, lineMap C.a y t ∈ facet (cuts D L) C.a := by
  have h0 : C.a ∈ C.plane := subset_affineSpan ℝ _ (mem_facet_self _ _)
  have hv := C.plane.vsub_mem_direction hy h0
  rw [plane,direction_affineSpan] at hv
  simpa only [lineMap_apply] using tangent h hv

theorem compare_dist {y : D.Apartment} (hy : y ∈ C.plane)
    (g : rationalPoints G) (agree : ∀ w ∈ facet (cuts D L) C.a,
      g • D.apartmentMap w = C.chartAt w) (u : D.Apartment) :
    letI := h.metric
    dist u y ≤ dist (C.chartAt u) (g • D.apartmentMap y) := by
  let _ := h.metric
  obtain ⟨t,ht,ha⟩ := (Patch.small_pos.and
    ((C.near_along h hy).filter_mono nhdsWithin_le_nhds)).exists
  have hi : t ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self ht
  have eq : line h (C.chartAt C.a) (g • D.apartmentMap y) t =
      C.chartAt (lineMap C.a y t) := by
    rw [← agree _ (mem_facet_self _ _),formula h _ _ _ _ hi,agree _ ha]
  have bound := contracting h (C.chartAt C.a) (C.chartAt u) (g • D.apartmentMap y) t hi
  have metric (a b : D.Apartment) : dist (C.chartAt a) (C.chartAt b) = dist a b :=
    (chart_iso h C.g).dist_eq a b
  rw [eq,show line h (C.chartAt C.a) (C.chartAt u) t =
    C.chartAt (lineMap C.a u t) from formula h _ _ _ _ hi,metric] at bound
  rw [lineMap_apply,lineMap_apply,dist_vadd_cancel_right,dist_smul₀,
    Real.norm_eq_abs,abs_of_pos ht.1,dist_vsub_cancel_right] at bound
  exact (mul_le_mul_iff_right₀ ht.1).mp bound

theorem extend (hz : 0 ∈ L)
    {x z : D.ReducedBuilding} {S : Set D.ReducedBuilding} :
    letI := h.metric
    C.region ∈ (strata h hz).top S → seg D (C.chartAt C.a) z ⊆ S → x ∈ closure C.region →
      ∃ u ∈ C.points, dist u x = dist x z ∧ dist u z = dist u x + dist x z := by
  let _ := h.metric
  intro top hit hx
  obtain ⟨g,y,hy,rfl,agree⟩ := C.common_span h hz z top hit
  change x ∈ closure (cell D L (C.g • D.apartmentMap C.a)) at hx
  rw [cell_closure h hz] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  have hw' : w ∈ closure (facet (cuts D L) C.a) := (CutSpace.closed_signs (cut_near h L w)).mpr hw
  have same : (D.translatedApartmentMap g) w = (D.translatedApartmentMap C.g) w :=
    closure_minimal (show facet (cuts D L) C.a ⊆ {a | D.translatedApartmentMap g a =
      D.translatedApartmentMap C.g a} from fun a ha => agree a ha)
      (isClosed_eq (chart_iso h g).continuous (chart_iso h C.g).continuous) hw'
  have kw : w ∈ C.plane := by
    apply CutSpace.in_plane (cut_near h L C.a)
    intro ψ hψ e
    exact sign_eq_zero_iff.mp ((hw ψ hψ).elim id (fun v => v.trans (sign_eq_zero_iff.mpr e)))
  let a := lineMap w y (-1:ℝ)
  have first : dist a w = dist w y := by unfold a; rw [dist_lineMap_left]; norm_num
  have twice : dist a y = 2 * dist w y := by
    unfold a; rw [dist_lineMap_right,Real.norm_eq_abs]; norm_num
  have ex : dist (D.translatedApartmentMap C.g w) (g • D.apartmentMap y) = dist w y := by
    rw [← same]; exact (chart_iso h g).dist_eq _ _
  have ea : dist (C.chartAt a) (D.translatedApartmentMap C.g w) = dist w y :=
    ((chart_iso h C.g).dist_eq a w).trans first
  refine ⟨C.chartAt a,⟨a,lineMap_mem _ kw hy,rfl⟩,ea.trans ex.symm,?_⟩
  apply le_antisymm (dist_triangle _ _ _)
  rw [ea,ex,← two_mul,← twice]
  exact C.compare_dist h hy g agree a

end Frame
end CuspidalInduction.RootMotion.Actual
