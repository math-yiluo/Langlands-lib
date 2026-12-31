import Langlands.Representation.CuspidalInduction.DepthFrame

/-! Two translated apartments of one cell. The connected transporter
fixes the entire cell. Its normalizer coordinate change preserves
tangent spaces and conjugates the groups attached to tangent vectors. -/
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

variable (hz : 0 ∈ L)

include h in
theorem chart_injective : Function.Injective C.chartAt := by
  intro y z e
  exact h.tr.injective (MulAction.injective C.g e)

include h hz

theorem contained : C.region ⊆ C.g • D.apartmentImage := by
  rw [C.coordinates h hz]
  rintro _ ⟨a,_,rfl⟩
  exact ⟨_,⟨a,rfl⟩,rfl⟩

theorem recover {y : D.Apartment} (hy : C.chartAt y ∈ C.region) :
    y ∈ facet (cuts D L) C.a := by
  rw [C.coordinates h hz] at hy
  obtain ⟨z,hz',eq⟩ := hy
  exact C.chart_injective h eq ▸ hz'

/- Use the first chart as coordinates for both apartments. The
connected change of chart is then already in the standard parahoric. -/
omit hz in
theorem apartment_change (g k : rationalPoints G) :
    ∃ n : normalizerPoints D.i, ∀ y : D.Apartment,
      g • D.apartmentMap y ∈ k • D.apartmentImage →
      g⁻¹ * (k * n.val) ∈ D.parahoricAt y := by
  let s := g⁻¹ * k
  obtain ⟨c,eq,all⟩ := h.tr.change D.isApartment_apartmentImage
    (show D.IsApartment (s • D.apartmentImage) from ⟨_,rfl⟩)
  let n : normalizerPoints D.i := ⟨s⁻¹ * c,
    D.toValuationBuildingData.hasNormalizerApartmentStabilizer_iff.mp h.tr.normalizer _ (by
      rw [mul_smul,eq,inv_smul_smul])⟩
  have e : g⁻¹ * (k * n.val) = c := by rw [← mul_assoc]; exact mul_inv_cancel_left s c
  refine ⟨n,fun y hy => ?_⟩
  rw [e,← h.tr.standard]
  apply all
  refine ⟨⟨y,rfl⟩,?_⟩
  change D.apartmentMap y ∈ (g⁻¹ * k) • D.apartmentImage
  rw [mul_smul,Set.mem_inv_smul_set_iff]
  exact hy

theorem change (eq : C.region = B.region) :
    ∃ n : normalizerPoints D.i, n • C.a ∈ facet (cuts D L) B.a ∧
      ∀ y ∈ facet (cuts D L) C.a,
        C.g⁻¹ * (B.g * n.val) ∈ D.parahoricAt y := by
  obtain ⟨n,f⟩ := apartment_change h C.g B.g
  have mem (z) (hz' : z ∈ facet (cuts D L) C.a) :
      C.g⁻¹ * (B.g * n.val) ∈ D.parahoricAt z := by
    apply f
    apply B.contained h hz
    rw [← eq,C.coordinates h hz]
    exact Set.mem_image_of_mem _ hz'
  refine ⟨n,?_,mem⟩
  have hit : C.chartAt C.a ∈ C.region := cell_inside _ _
  have m : B.chartAt (n • C.a) = C.chartAt C.a := by
    have fx := (parahoric_fixed h (mem _ (mem_facet_self _ _))).2
    rw [mul_smul,inv_smul_eq_iff,mul_smul,D.normalizer_smul_apartmentMap] at fx
    exact fx
  exact B.recover h hz (m.symm ▸ (eq ▸ hit : C.chartAt C.a ∈ B.region))

omit h hz in
theorem plane_map (n : normalizerPoints D.i) (e : n • C.a ∈ facet (cuts D L) B.a) :
    (∀ y ∈ C.plane, n • y ∈ B.plane) ∧
    General D (vectorSpan ℝ (facet (cuts D L) B.a)) (translationAction D.i n C.v) := by
  let f := (D.normalizerAction n).toAffineMap
  have map : f '' facet (cuts D L) C.a = facet (cuts D L) B.a :=
    (image_facet (cut_normalizer L n) C.a).trans (facet_eq_of_mem e)
  constructor
  · intro y hy
    have m : f y ∈ C.plane.map f := ⟨y,hy,rfl⟩
    rw [plane,AffineSubspace.map_span,map] at m
    exact m
  rw [← map,← AffineMap.map_vectorSpan]
  exact general_transform C.general n

end Frame
end CuspidalInduction.RootMotion.Actual
