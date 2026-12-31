import Langlands.Representation.CuspidalInduction.CutStrata
import Langlands.Representation.CuspidalInduction.Extend

/-! Common-apartment line segments are independent of the translated
chart by the endpoint-distance criterion for the NPC metric. -/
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


open AffineMap
theorem distances (g : rationalPoints G) (a b : D.Apartment)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    letI := h.metric
    let X := g • D.apartmentMap a
    let Y := g • D.apartmentMap b
    let Z := g • D.apartmentMap (lineMap a b t)
    dist X Z = t * dist X Y ∧ dist Z Y = (1-t) * dist X Y := by
  let _ := h.metric
  dsimp only
  have e (u v : D.Apartment) :
      dist (g • D.apartmentMap u) (g • D.apartmentMap v) = dist u v :=
    (chart_iso h g).dist_eq u v
  rw [e,e,e]
  have d (u v : ℝ) :
      dist (lineMap a b u) (lineMap a b v) = |u-v| * dist a b := by
    rw [dist_lineMap_lineMap,Real.dist_eq]
  constructor
  · simpa only [lineMap_apply_zero,zero_sub,abs_neg,abs_of_nonneg ht.1] using d 0 t
  simpa only [lineMap_apply_one,abs_sub_comm t (1:ℝ),abs_of_nonneg (sub_nonneg.mpr ht.2)] using d t 1

include h in
theorem interpolation (g k : rationalPoints G) (a b x z : D.Apartment)
    (e : g • D.apartmentMap a = k • D.apartmentMap x)
    (f : g • D.apartmentMap b = k • D.apartmentMap z)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    g • D.apartmentMap (AffineMap.lineMap a b t) =
      k • D.apartmentMap (AffineMap.lineMap x z t) := by
  let _ := h.metric
  obtain ⟨i,j⟩ := distances h g a b ht
  obtain ⟨u,v⟩ := distances h k x z ht
  rw [e,f] at i j
  apply Langlands.Geometry.Metric.KP.eq_of_dist_eq_of_dist_add_eq h.npc
    (i.trans u.symm) (j.trans v.symm)
  rw [i,j]
  ring

def seg (D : ParahoricBuildingData G) (x z : D.ReducedBuilding) : Set D.ReducedBuilding :=
  {y | ∃ (g : rationalPoints G) (a b : D.Apartment) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 ∧
    g • D.apartmentMap a = x ∧ g • D.apartmentMap b = z ∧
    y = g • D.apartmentMap (AffineMap.lineMap a b t)}

include h in
theorem straight (k : rationalPoints G) (x z : D.Apartment)
    (y : D.ReducedBuilding) (hy : y ∈ seg D (k • D.apartmentMap x)
      (k • D.apartmentMap z)) : ∃ t ∈ Set.Icc (0:ℝ) 1,
        y = k • D.apartmentMap (AffineMap.lineMap x z t) := by
  obtain ⟨g,a,b,t,ht,e,f,rfl⟩ := hy
  exact ⟨t,ht,interpolation h g k a b x z e f ht⟩

end CuspidalInduction.RootMotion.Actual
