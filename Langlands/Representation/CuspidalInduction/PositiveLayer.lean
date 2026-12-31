import Langlands.Representation.CuspidalInduction.CompactStabilizerInclusion
import Langlands.Geometry.Building.MoyPrasadCommutatorGenerators

/-! Commutators at the actual positive level land in the strict group.
The estimate is transported with both factors by the same chart. -/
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

theorem positive_commutator {r : ℝ≥0} (hr : 0 < r) (x : D.ReducedBuilding)
    {a b : rationalPoints G} (ha : a ∈ weak h x r) (hb : b ∈ weak h x r) :
    a*b*a⁻¹*b⁻¹ ∈ strict h x r := by
  obtain ⟨g,y,rfl⟩ := D.exists_smul_apartmentMap x
  rw [← (weak_conjugate h g _ r).eq_map,weak_chart] at ha hb
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  let _ := h.metric
  apply (h.level.strict _ r _).mpr
  refine ⟨r+r,lt_add_of_pos_right r hr,?_⟩
  change _ ∈ weak h _ (r+r)
  rw [← (weak_conjugate h g _ (r+r)).eq_map,weak_chart]
  have c := (Z h).commutator_moyPrasad_le h.data.apartment
    h.data.filtration h.data.double y r r (Subgroup.commutator_mem_commutator hu hv)
  exact ⟨u*v*u⁻¹*v⁻¹,c,by simp only [map_mul,map_inv]⟩

theorem strict_le_weak (x : D.ReducedBuilding) (r : ℝ≥0) :
    strict h x r ≤ weak h x r := by
  intro g hg
  let _ := h.metric
  obtain ⟨s,hs,e⟩ := (h.level.strict x r g).mp hg
  exact h.level.weak x hs.le e

theorem layer_normal (x : D.ReducedBuilding) (r : ℝ≥0) (k : weak h x r) :
    MovesGroup k.val (strict h x r) (strict h x r) := by
  have f : k.val ∈ MulAction.stabilizer (rationalPoints G) x :=
    compact_sub D x (weak_compact_le h x r k.property)
  have e := conjugate h k.val x r
  rwa [MulAction.mem_stabilizer_iff.mp f] at e

theorem strict_normal (x : D.ReducedBuilding) (r : ℝ≥0) :
    ((strict h x r).subgroupOf (weak h x r)).Normal := by
  constructor
  intro g hg k
  exact (layer_normal h x r k g.val).mp hg

end CuspidalInduction.RootMotion.Actual
