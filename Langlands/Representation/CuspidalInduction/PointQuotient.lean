import Langlands.Representation.CuspidalInduction.CentralFixer
import Langlands.Representation.CuspidalInduction.MaximalCompact
import Langlands.Representation.CuspidalInduction.PowerBound

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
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

open Langlands.Plancherel CuspidalInduction.Cover

include h in
theorem upstairs_maximal {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {q : E →* rationalPoints G} (ext : Extension q) (x : D.ReducedBuilding) :
    IsGreatest {K : Subgroup E |
      K ≤ (MulAction.stabilizer (rationalPoints G) x).comap q ∧ IsCompact (K : Set E)}
      ((D.compactStabilizer x).comap q) ∧
      IsOpen ((D.compactStabilizer x).comap q : Set E) := by
  obtain ⟨⟨⟨le,cp⟩,mx⟩,op⟩ := maximal_compact h x
  refine ⟨⟨⟨Subgroup.comap_mono le,(Cover.proper ext).isCompact_preimage cp⟩,?_⟩,
    op.preimage ext.cont⟩
  rintro K ⟨incl,cpt⟩
  exact Subgroup.map_le_iff_le_comap.mp
    (mx (show K.map q ∈ _ from ⟨Subgroup.map_le_iff_le_comap.mpr incl,cpt.image ext.cont⟩))

variable (idx : (rationalCommonNormKernel G ⊔ Subgroup.center (rationalPoints G)).FiniteIndex)
include idx

theorem finite_central_index (D : ParahoricBuildingData G) (x : D.ReducedBuilding) :
    ((D.compactStabilizer x ⊔ Subgroup.center (rationalPoints G)).comap
      (MulAction.stabilizer (rationalPoints G) x).subtype).FiniteIndex := by
  let H := MulAction.stabilizer (rationalPoints G) x
  let _ := idx
  apply Subgroup.finiteIndex_of_le (H := (rationalCommonNormKernel G ⊔
    Subgroup.center (rationalPoints G)).comap H.subtype)
  intro g hg
  obtain ⟨k,hk,z,hz,e⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  have kh : k ∈ H := by
    have a := H.mul_mem g.property (H.inv_mem (center_fixes D x hz))
    change k*z = g.val at e
    rwa [← e,mul_inv_cancel_right] at a
  exact Subgroup.mem_sup_of_normal_right.mpr ⟨k,by rw [compact_eq]; exact ⟨kh,hk⟩,z,hz,e⟩

include h

theorem bounded_point (x : D.ReducedBuilding) :
    CompactModulo (Subgroup.center (rationalPoints G))
      (MulAction.stabilizer (rationalPoints G) x : Set (rationalPoints G)) := by
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact CompactModulo.of_finite_index (compact_fixer h x) (finite_central_index idx D x)

theorem point_quotient (x : D.ReducedBuilding) :
    let H := MulAction.stabilizer (rationalPoints G) x
    CompactSpace (H ⧸ (Subgroup.center (rationalPoints G)).subgroupOf H) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact (bounded_point h idx x).quotient (center_fixes D x)
    ((MulAction.stabilizer (rationalPoints G) x).isClosed_of_isOpen (h.level.openStab x))

theorem upstairs_quotient {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {q : E →* rationalPoints G} (ext : Extension q)
    (fg : ZCompact.AlmostFG (Subgroup.center (rationalPoints G))) (x : D.ReducedBuilding) :
    let H := (MulAction.stabilizer (rationalPoints G) x).comap q
    CompactSpace (H ⧸ (Subgroup.center E).subgroupOf H) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let H := (MulAction.stabilizer (rationalPoints G) x).comap q
  have b : CompactModulo (Subgroup.center E) (H : Set E) :=
    lift_mod_center ext fg (bounded_point h idx x)
  exact b.quotient (fun _ he => center_fixes D x (project_center ext.onto he))
    (H.isClosed_of_isOpen ((h.level.openStab x).preimage ext.cont))

end CuspidalInduction.RootMotion.Actual
