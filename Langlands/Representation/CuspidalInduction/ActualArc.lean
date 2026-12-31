import Langlands.Representation.CuspidalInduction.Interpolation
import Langlands.Representation.CuspidalInduction.Discrete

/-! Metric and segment tests for the actual reduced KP building. -/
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

theorem iso_smul :
    letI := h.metric
    IsIsometricSMul (rationalPoints G) D.ReducedBuilding := by
  let _ := h.metric
  exact ⟨fun g => Isometry.of_dist_eq (action_dist h g)⟩

theorem arcs :
    letI := h.metric
    HasArcs (seg D) := by
  let _ := h.metric
  intro x z ne
  obtain ⟨⟨g,a,b,rfl,rfl⟩⟩ := pair h x z
  let c := D.translatedApartmentMap g
  have hi : Isometry c := chart_iso h g
  have nab : a ≠ b := by intro e; apply ne; rw [e]
  have hc : Continuous (AffineMap.lineMap (k := ℝ) a b) := by
    simp only [show (⇑(AffineMap.lineMap (k := ℝ) a b)) =
        (fun t : ℝ => t • (b -ᵥ a) +ᵥ a) from funext (AffineMap.lineMap_apply a b)]
    have h₁ : Continuous (fun t : ℝ => t • (b -ᵥ a)) :=
      (continuous_id (X := ℝ)).smul (continuous_const (y := b -ᵥ a))
    exact h₁.vadd (continuous_const (y := a))
  refine ⟨c ∘ AffineMap.lineMap a b, (hi.continuous.comp hc).continuousOn,
    (hi.injective.comp (AffineMap.lineMap_injective ℝ nab)).injOn,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨g,a,b,t,ht,rfl,rfl,rfl⟩

include h in
theorem singleton (x y : D.ReducedBuilding) (hy : y ∈ seg D x x) : y = x := by
  obtain ⟨g,a,rfl⟩ := D.exists_smul_apartmentMap x
  obtain ⟨t,_,rfl⟩ := straight h g a a y hy
  rw [AffineMap.lineMap_same_apply]

theorem along_inside (s : ℝ≥0) (x z y : D.ReducedBuilding)
    (hy : y ∈ seg D x z) :
    Along (strict h x s ⊓ strict h y s) (strict h y s) (strict h z s ⊓ strict h y s) := by
  let _ := h.metric
  obtain ⟨g,a,b,t,ht,rfl,rfl,rfl⟩ := hy
  exact h.data.ex.building_along h.level h.law g a b s ht

theorem along_actual (s : ℝ≥0) (x z y : D.ReducedBuilding)
    (hy : y ∈ seg D x z) : Along (strict h x s) (strict h y s) (strict h z s) := by
  constructor
  intro k hk
  obtain ⟨u,hu,m,hm,n,hn,eq⟩ := (along_inside h s x z y hy).factor k hk
  exact ⟨u,hu.1,m,⟨hm.1.1,hm.2.1⟩,n,hn.1,eq⟩

end CuspidalInduction.RootMotion.Actual
