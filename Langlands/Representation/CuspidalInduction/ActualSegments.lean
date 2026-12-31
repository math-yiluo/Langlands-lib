import Langlands.Representation.CuspidalInduction.ActualLine
import Langlands.Representation.CuspidalInduction.Extend

/-! Segment restriction and parametrization, verified on any one
apartment containing the two original endpoints. -/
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

theorem scale (x z : D.ReducedBuilding) (r s : ℝ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    letI := h.metric
    dist (line h x z r) (line h x z s) = |r-s| * dist x z := by
  let _ := h.metric
  obtain ⟨⟨g,a,b,rfl,rfl⟩⟩ := pair h x z
  have e (u v : D.Apartment) :
      dist (g • D.apartmentMap u) (g • D.apartmentMap v) = dist u v :=
    (chart_iso h g).dist_eq u v
  rw [formula h _ _ _ _ hr,formula h _ _ _ _ hs,e,e,dist_lineMap_lineMap,Real.dist_eq]

theorem portions :
    letI := h.metric
    Segments (line h) (seg D) := by
  let _ := h.metric
  constructor
  · intro x z
    obtain ⟨⟨g,a,b,rfl,rfl⟩⟩ := pair h x z
    rw [formula h _ _ _ _ ⟨le_rfl,zero_le_one⟩,lineMap_apply_zero]
  · intro x z
    obtain ⟨⟨g,a,b,rfl,rfl⟩⟩ := pair h x z
    rw [formula h _ _ _ _ ⟨zero_le_one,le_rfl⟩,lineMap_apply_one]
  · intro x z r hr
    have c : Tendsto (fun s : ℝ => |s-r| * dist x z) (𝓝[Set.Icc (0:ℝ) 1] r) (𝓝 0) := by
      have k : Continuous (fun s : ℝ => |s-r| * dist x z) := by fun_prop
      have p := (k.continuousWithinAt (x := r) (s := Set.Icc (0:ℝ) 1)).tendsto
      simpa only [sub_self,abs_zero,zero_mul] using p
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact c.congr' (eventually_mem_nhdsWithin.mono fun s hs => (scale h x z s r hs hr).symm)
  · intro x z
    rw [seg_line h]
    rfl
  · intro x z a ha b hb t ht
    obtain ⟨⟨g,u,v,rfl,rfl⟩⟩ := pair h x z
    have e : lineMap a b t = a + t*(b-a) := by rw [lineMap_apply_ring',add_comm]
    have hi : lineMap a b t ∈ Set.Icc (0:ℝ) 1 :=
      (convex_Icc _ _).segment_subset ha hb (lineMap_mem_segment ℝ _ _ ht)
    rw [formula h _ _ _ _ ha,formula h _ _ _ _ hb,formula h _ _ _ _ ht,
      ← apply_lineMap,← e,formula h _ _ _ _ hi]

def flat (g : rationalPoints G) (o : D.Apartment) :
    letI := h.metric
    FlatChart (line h) (TranslationSpace D.i) := by
  let _ := h.metric
  refine ⟨fun v => g • D.apartmentMap (v +ᵥ o),?_,?_⟩
  · intro v w
    exact ((chart_iso h g).dist_eq (v +ᵥ o) (w +ᵥ o)).trans
      ((AffineIsometryEquiv.vaddConst ℝ o).isometry.dist_eq v w)
  · intro v w t ht
    rw [formula h _ _ _ _ ht]
    exact congrArg (fun a => g • D.apartmentMap a)
      ((AffineEquiv.vaddConst ℝ o).apply_lineMap v w t).symm

end CuspidalInduction.RootMotion.Actual
