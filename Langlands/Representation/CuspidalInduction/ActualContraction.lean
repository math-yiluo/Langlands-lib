import Langlands.Representation.CuspidalInduction.ActualSegments
/-! Locally a third point can be included in any apartment through
a nearby point. This gives a local radial equality, hence contraction
on the full building by subdivision of just the opposite segment. -/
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

theorem neighboring_charts (x : D.ReducedBuilding) :
    letI := h.metric
    ∀ᶠ y in 𝓝 x, ∀ k : rationalPoints G, y ∈ Set.range (D.translatedApartmentMap k) →
      x ∈ Set.range (D.translatedApartmentMap k) := by
  let _ := h.metric
  have hz : (0:ℝ≥0) ∈ [0] := by simp
  filter_upwards [(strata h hz).near x] with y hy
  intro k yk
  obtain ⟨b,rfl⟩ := yk
  change x ∈ closure (cell D [0] (k • D.apartmentMap b)) at hy
  rw [cell_closure h hz] at hy
  exact Set.image_subset_range _ _ hy

theorem radial (o x : D.ReducedBuilding) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    letI := h.metric
    ∀ᶠ z in 𝓝 x, dist (line h o x t) (line h o z t) = t * dist x z := by
  let _ := h.metric
  filter_upwards [neighboring_charts h x] with z hz
  obtain ⟨⟨g,a,c,rfl,rfl⟩⟩ := pair h o z
  obtain ⟨b,rfl⟩ := hz g ⟨c,rfl⟩
  let M := flat h g a
  have eq (v : D.Apartment) : M.f (v -ᵥ a) = g • D.apartmentMap v := by
    change g • D.apartmentMap ((v -ᵥ a) +ᵥ a) = _
    rw [vsub_vadd]
  change dist (line h (g • D.apartmentMap a) (g • D.apartmentMap b) t)
      (line h (g • D.apartmentMap a) (g • D.apartmentMap c) t) =
      t * dist (g • D.apartmentMap b) (g • D.apartmentMap c)
  rw [← eq a,← eq b,← eq c,M.straight _ _ _ ht,M.straight _ _ _ ht,
    M.metric,M.metric,contract_vectors _ _ _ ht.1]

theorem contracting :
    letI := h.metric
    Contracting (line h) := by
  let _ := h.metric
  intro o x z t ht
  let p : ℝ → D.ReducedBuilding := fun r => line h o (line h x z r) t
  have S := portions h
  have bound : dist (p 1) (p 0) ≤ t * dist x z := by
    apply radial_interval
    intro r hr
    have near := (S.cont x z r hr).tendsto.eventually (radial h o _ t ht)
    filter_upwards [near,self_mem_nhdsWithin] with s hs hs'
    unfold p
    rw [dist_comm,hs,scale h x z r s hr hs',abs_sub_comm,mul_left_comm]
  simpa only [p,S.finish,S.start,dist_comm (line h o z t) (line h o x t)] using bound

end CuspidalInduction.RootMotion.Actual
