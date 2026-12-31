import Langlands.Representation.CuspidalInduction.RecutFrame
import Langlands.Representation.CuspidalInduction.CommonCuts

/-! Preservation of every offered flat at full rank on the actual KP
building. Only membership of depths in the lists is used. -/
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

variable {L M : List ℝ≥0} {b : ℝ≥0}

theorem offered_recut (hL : 0 ∈ L) (hM : 0 ∈ M) (comp : L ⊆ M ∨ M ⊆ L)
    (y : D.ReducedBuilding) (same : grade D M y = grade D L y) :
    (cover h b hL).offers (cell D L y) ⊆ (cover h b hM).offers (cell D M y) := by
  rintro _ ⟨C,eq,rfl⟩
  have mem : y ∈ C.region := by rw [eq];exact cell_inside L y
  obtain ⟨B,r,e⟩ := C.recut h hL hM comp mem same
  exact ⟨B,r,(e b).symm⟩

theorem grid_finer (hL : 0 ∈ L) (hM : 0 ∈ M) (lb : b ∈ L) (sub : L ⊆ M) :
    letI := h.metric
    (grid h b hL lb).Finer (grid h b hM (sub lb)) := by
  let _ := h.metric
  refine ⟨subdivide h hL hM sub,fun y e => ?_⟩
  exact Set.Subset.antisymm (offered_recut h hL hM (.inl sub) y e)
    (offered_recut h hM hL (.inr sub) y e.symm)

variable {past extra : List ℝ≥0}

theorem more_cuts (b : ℝ≥0) (sub : past ⊆ extra) :
    letI := h.metric
    ((geometry h).grid b past).Finer ((geometry h).grid b extra) := by
  let _ := h.metric
  apply grid_finer h (L := 0 :: b :: past) (M := 0 :: b :: extra)
    (by simp) (by simp) (by simp)
  intro t ht
  simp only [List.mem_cons] at ht ⊢
  exact ht.imp_right (fun he => he.imp_right (fun hv => sub hv))

theorem retains :
    letI := h.metric
    (geometry h).Retains := by
  let _ := h.metric
  exact fun b _ _ sub => more_cuts h b sub

end CuspidalInduction.RootMotion.Actual
