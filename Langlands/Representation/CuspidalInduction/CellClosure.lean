import Langlands.Representation.CuspidalInduction.CellGrade

/-! Closed faces and dimension comparisons in the actual metric. -/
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

variable {L M : List ℝ≥0} (hz : 0 ∈ L)
include hz

theorem cell_closure (g : rationalPoints G) (a : D.Apartment) :
    letI := h.metric
    closure (cell D L (g • D.apartmentMap a)) =
      D.translatedApartmentMap g '' facetClosure (cuts D L) a := by
  let _ := h.metric
  let _ := D.toValuationBuildingData.apartment_completeSpace
  have eq : closure (facet (cuts D L) a) = facetClosure (cuts D L) a :=
    Set.ext fun x => CutSpace.closed_signs (cut_near h L x)
  rw [cell_chart h hz,(chart_iso h g).isClosedEmbedding.closure_image_eq,eq]

theorem cell_whole (p q : D.ReducedBuilding) :
    letI := h.metric
    p ∈ closure (cell D L q) → cell D L p ⊆ closure (cell D L q) := by
  let _ := h.metric
  obtain ⟨g,a,rfl⟩ := D.exists_smul_apartmentMap q
  rw [cell_closure h hz]
  rintro ⟨b,hb,rfl⟩
  change cell D L (g • D.apartmentMap b) ⊆ _
  rw [cell_chart h hz]
  exact Set.image_mono (facet_subset_facetClosure_iff.mpr hb)

theorem cell_frontier (p q : D.ReducedBuilding) :
    letI := h.metric
    p ∈ closure (cell D L q) → cell D L p = cell D L q ∨ grade D L p < grade D L q := by
  let _ := h.metric
  obtain ⟨g,a,rfl⟩ := D.exists_smul_apartmentMap q
  rw [cell_closure h hz]
  rintro ⟨b,hb,rfl⟩
  change cell D L (g • D.apartmentMap b) = _ ∨ grade D L (g • D.apartmentMap b) < _
  rw [grade_chart h hz,grade_chart h hz]
  apply or_iff_not_imp_right.mpr
  intro hn
  have rel := CutSpace.lower hb (cut_near h L) (le_of_not_gt hn)
  exact cell_same h hz ⟨g,a,b,rfl,rfl,(facetRel_equivalence _).symm rel⟩

theorem grade_local (hm : 0 ∈ M) (p : D.ReducedBuilding) :
    letI := h.metric
    (∀ᶠ q in 𝓝 p, q ∈ cell D L p → q ∈ cell D M p) → grade D L p ≤ grade D M p := by
  let _ := h.metric
  obtain ⟨g,a,rfl⟩ := D.exists_smul_apartmentMap p
  rw [grade_chart h hz,grade_chart h hm]
  intro near
  apply Submodule.finrank_mono
  apply CutSpace.local_le
  filter_upwards [((chart_iso h g).continuous.tendsto a).eventually near] with b hb
  intro hba
  have m := hb ⟨g,a,b,rfl,rfl,hba⟩
  rw [cell_chart h hm] at m
  obtain ⟨c,hc,e⟩ := m
  exact (chart_iso h g).injective e ▸ hc

end CuspidalInduction.RootMotion.Actual
