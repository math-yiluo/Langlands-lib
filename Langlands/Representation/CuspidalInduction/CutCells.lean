import Langlands.Representation.CuspidalInduction.CutArrangement
import Langlands.Representation.CuspidalInduction.CutGroups


/-! Descend the sign cells to the reduced building. At a common point
use a single actual normalizer on its whole original facet, which
contains the new cell since the list includes zero. -/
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

def cell (D : ParahoricBuildingData G) (L : List ℝ≥0) (p : D.ReducedBuilding) :
    Set D.ReducedBuilding :=
  {q | ∃ (g : rationalPoints G) (a b : D.Apartment),
    g • D.apartmentMap a = p ∧ g • D.apartmentMap b = q ∧
    facetRel (cuts D L) a b}

variable {L M : List ℝ≥0} (hz : 0 ∈ L)

theorem cell_inside (L : List ℝ≥0) (p : D.ReducedBuilding) : p ∈ cell D L p := by
  obtain ⟨g,a,e⟩ := D.exists_smul_apartmentMap p
  exact ⟨g,a,a,e,e,mem_facet_self _ _⟩

theorem cell_mono (sub : L ⊆ M) (p : D.ReducedBuilding) : cell D M p ⊆ cell D L p := by
  rintro _ ⟨g,a,b,e,f,r⟩
  exact ⟨g,a,b,e,f,fun _ ht => r _ (cuts_mono sub ht)⟩

theorem cell_action (L : List ℝ≥0) (g : rationalPoints G) (p q : D.ReducedBuilding) :
    q ∈ cell D L p ↔ g • q ∈ cell D L (g • p) := by
  constructor
  · rintro ⟨k,a,b,rfl,rfl,rel⟩
    exact ⟨g*k,a,b,mul_smul _ _ _,mul_smul _ _ _,rel⟩
  rintro ⟨k,a,b,e,f,rel⟩
  exact ⟨g⁻¹*k,a,b,by rw [mul_smul,e,inv_smul_smul],by rw [mul_smul,f,inv_smul_smul],rel⟩

theorem cell_const {r : ℝ≥0} (hr : r ∈ L) {p q : D.ReducedBuilding}
    (hq : q ∈ cell D L p) : weak h q r = weak h p r ∧ strict h q r = strict h p r := by
  obtain ⟨g,a,b,rfl,rfl,rel⟩ := hq
  exact translated_const h g hr ((facetRel_equivalence _).symm rel)

include h hz

theorem transition (g k : rationalPoints G) (a b : D.Apartment)
    (e : g • D.apartmentMap a = k • D.apartmentMap b) :
    ∃ n : normalizerPoints D.i, n • a = b ∧
      ∀ z ∈ facetClosure (cuts D L) a, g • D.apartmentMap z =
        k • D.apartmentMap (n • z) := by
  have eq : (k⁻¹ * g) • D.apartmentMap a = D.apartmentMap b := by
    rw [mul_smul,e,inv_smul_smul]
  let m := k⁻¹ * g
  let B := m • D.apartmentImage
  have he : m • D.apartmentMap a = D.apartmentMap b := eq
  obtain ⟨c,hc,carry,_⟩ := Connected.carries h.tr (show D.IsApartment B from ⟨m,rfl⟩)
    D.isApartment_apartmentImage (show D.apartmentMap b ∈ B ∩ D.apartmentImage from
      ⟨⟨_,⟨a,rfl⟩,he⟩,⟨b,rfl⟩⟩)
  let n : normalizerPoints D.i := ⟨c*m,
    D.toValuationBuildingData.hasNormalizerApartmentStabilizer_iff.mp h.tr.normalizer _ (by
      rw [mul_smul];exact carry)⟩
  have image (z : D.Apartment) : D.apartmentMap (n • z) = c • (m • D.apartmentMap z) := by
    rw [← D.normalizer_smul_apartmentMap]
    exact mul_smul _ _ _
  have hn : n • a = b := h.tr.injective ((image a).trans (by
    rw [he]; exact ((Connected.belongs D).mp hc).2))
  refine ⟨n,hn,fun z hz' => ?_⟩
  have face : n • z ∈ facetClosure D.affineRoots b := by
    rw [← hn]
    intro ψ hψ
    exact hz' _ ((comp_mem_iff (cut_normalizer L n) ψ).mpr (zero_subset hz hψ))
  have fix := ((Connected.belongs D).mp (Connected.incident h.data h.tr face hc)).2
  have f : m • D.apartmentMap z = D.apartmentMap (n • z) :=
    MulAction.injective c ((image z).symm.trans fix.symm)
  change (k⁻¹ * g) • D.apartmentMap z = _ at f
  rwa [mul_smul,inv_smul_eq_iff] at f

theorem cell_chart (g : rationalPoints G) (a : D.Apartment) :
    cell D L (g • D.apartmentMap a) =
      D.translatedApartmentMap g '' facet (cuts D L) a := by
  ext q
  constructor
  · rintro ⟨k,b,c,e,rfl,rel⟩
    obtain ⟨n,rfl,eq⟩ := transition h hz k g b a e
    exact ⟨n • c,(facetRel_apply_iff (cut_normalizer L n) b c).mpr rel,
      (eq c (facet_subset_facetClosure _ _ rel)).symm⟩
  rintro ⟨b,hb,rfl⟩
  exact ⟨g,a,b,rfl,rfl,hb⟩

theorem cell_same {p q : D.ReducedBuilding} (hq : q ∈ cell D L p) :
    cell D L q = cell D L p := by
  obtain ⟨g,a,b,rfl,rfl,rel⟩ := hq
  rw [cell_chart h hz,cell_chart h hz,facet_eq_of_mem (show b ∈ facet (cuts D L) a from rel)]

end CuspidalInduction.RootMotion.Actual
