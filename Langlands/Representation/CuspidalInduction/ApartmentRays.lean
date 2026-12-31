import Langlands.Representation.CuspidalInduction.TwoRays
import Langlands.Representation.CuspidalInduction.FrameCompare

/-! A pair of opposite rays in the reduced building belongs to one
apartment. Use a compact subgroup only to select the apartment. -/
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

open AffineMap
theorem straight_metric :
    letI := h.metric
    StraightMetric (line h) := by
  let _ := h.metric
  refine ⟨h.npc,contracting h,?_⟩
  intro x z t ht
  obtain ⟨⟨g,a,b,rfl,rfl⟩⟩ := pair h x z
  have m (p q : D.Apartment) :
      dist (g • D.apartmentMap p) (g • D.apartmentMap q) = dist p q :=
    (chart_iso h g).dist_eq _ _
  rw [formula h _ _ _ _ ht,m,m,m,dist_left_lineMap,dist_lineMap_right,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨rfl,rfl⟩

theorem contains_between {A : Set D.ReducedBuilding} (ha : D.IsApartment A) :
    letI := h.metric
    ∀ x ∈ A, ∀ z ∈ A, ∀ p, dist x z = dist x p + dist p z → p ∈ A := by
  let _ := h.metric
  rintro x hx z hz p hp
  obtain ⟨t,ht,e|e⟩ := (straight_metric h).portion hp
  · obtain ⟨g,rfl⟩ := ha
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hx
    obtain ⟨_,⟨b,rfl⟩,rfl⟩ := hz
    rw [← e,formula h _ _ _ _ ⟨ht.1.le,ht.2⟩]
    exact ⟨_,⟨_,rfl⟩,rfl⟩
  exact e ▸ hx

theorem orbit_cont (p : D.ReducedBuilding) :
    letI := h.metric
    Continuous (fun g : rationalPoints G => g • p) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  apply continuous_iff_continuousAt.mpr
  intro g
  have lim : Tendsto (fun a : rationalPoints G => g⁻¹ * a) (𝓝 g) (𝓝 1) := by
    have c : Continuous (fun a : rationalPoints G => g⁻¹ * a) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using c.tendsto g
  apply tendsto_const_nhds.congr'
  filter_upwards [lim.eventually ((h.level.isOpen p 0).mem_nhds (strict h p 0).one_mem)] with a ha
  have e := MulAction.mem_stabilizer_iff.mp (h.level.fixes p 0 ha)
  rw [mul_smul,inv_smul_eq_iff] at e
  exact e.symm

theorem apartment_rays {x z : D.ReducedBuilding}
    (ne : x ≠ z) (P Q : ℝ → D.ReducedBuilding) :
    letI := h.metric
    EndRay x z P → EndRay z x Q →
      ∃ g : rationalPoints G, ∀ t : ℝ, 0 ≤ t →
        P t ∈ g • D.apartmentImage ∧ Q t ∈ g • D.apartmentImage := by
  let _ := h.metric
  let _ := D.toValuationBuildingData.apartment_completeSpace
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro hp hq
  obtain ⟨g,a,ea⟩ := D.exists_smul_apartmentMap x
  let A := g • D.apartmentImage
  have cl : IsClosed A := by
    unfold A
    rw [← range_translatedApartmentMap]
    exact (chart_iso h g).isClosedEmbedding.isClosed_range
  let K := D.compactStabilizer x
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (compact_fixer h x)
  have ct (p : D.ReducedBuilding) : Continuous (fun k : K => k.val⁻¹ • p) :=
    (orbit_cont h p).comp continuous_subtype_val.inv
  have each (b : ℝ) (hb : 1 ≤ b) :
      ∃ k ∈ K, ∀ t ∈ Set.Icc 0 b, P t ∈ k • A ∧ Q t ∈ k • A := by
    obtain ⟨B,hB,u,v⟩ := h.tr.common (P b) (Q b)
    have span := hp.span hq (straight_metric h) ne hb (contains_between h hB) u v
    have xb := (span 0 ⟨le_rfl,zero_le_one.trans hb⟩).1
    rw [hp.base] at xb
    obtain ⟨k,hk,eq,_⟩ := Connected.carries h.tr (show D.IsApartment A from ⟨g,rfl⟩)
      hB (x := x) ⟨⟨_,⟨a,rfl⟩,ea⟩,xb⟩
    exact ⟨k,D.mem_compactStabilizer.mpr ⟨D.zeroDatum.zeroSubgroup_le_rationalCommonNormKernel hk.1,((Connected.belongs D).mp hk).2⟩,by rw [eq]; exact span⟩
  obtain ⟨k,_,ok⟩ := both_rays P Q cl ct each
  exact ⟨k*g,by rw [mul_smul]; exact ok⟩

end CuspidalInduction.RootMotion.Actual
