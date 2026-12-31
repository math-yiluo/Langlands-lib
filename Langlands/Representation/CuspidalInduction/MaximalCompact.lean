import Langlands.Representation.CuspidalInduction.CompactCharts
import Langlands.Representation.Plancherel.RationalCharacterTopology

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

open Langlands.Plancherel

theorem compact_eq (D : ParahoricBuildingData G) (x : D.ReducedBuilding) :
    D.compactStabilizer x =
      MulAction.stabilizer (rationalPoints G) x ⊓ rationalCommonNormKernel G := by
  ext g
  rw [D.mem_compactStabilizer,Subgroup.mem_inf,MulAction.mem_stabilizer_iff,and_comm]

theorem compact_conjugate (D : ParahoricBuildingData G) (g : rationalPoints G)
    (x : D.ReducedBuilding) :
    MovesGroup g (D.compactStabilizer x) (D.compactStabilizer (g • x)) := by
  have n : MovesGroup g (rationalCommonNormKernel G) (rationalCommonNormKernel G) :=
    Subgroup.mem_normalizer_iff.mp (show g ∈ Subgroup.normalizer
      (rationalCommonNormKernel G : Set _) by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top g)
  rw [compact_eq,compact_eq]
  exact (MovesGroup.of_map (MulAction.stabilizer_smul_eq_stabilizer_map_conj g x).symm).inf n

theorem weak_compact_le (x : D.ReducedBuilding) (r : ℝ≥0) :
    weak h x r ≤ D.compactStabilizer x := by
  obtain ⟨g,y,rfl⟩ := D.exists_smul_apartmentMap x
  rw [← (weak_conjugate h g _ r).eq_map,← (compact_conjugate D g _).eq_map,weak_chart]
  apply Subgroup.map_mono
  apply ((Z h).moyPrasad_le_parahoricAt y r).trans
  rw [← h.tr.standard]
  exact fun _ hg => D.mem_compactStabilizer.mpr
    ⟨D.zeroDatum.zeroSubgroup_le_rationalCommonNormKernel hg.1,((Connected.belongs D).mp hg).2⟩

theorem strict_compact_le (x : D.ReducedBuilding) (r : ℝ≥0) :
    strict h x r ≤ D.compactStabilizer x := by
  let _ := h.metric
  intro g hg
  obtain ⟨s,_,hs⟩ := (h.level.strict x r g).mp hg
  exact weak_compact_le h x s hs

include h in
theorem maximal_compact (x : D.ReducedBuilding) :
    IsGreatest {K : Subgroup (rationalPoints G) |
      K ≤ MulAction.stabilizer (rationalPoints G) x ∧ IsCompact (K : Set (rationalPoints G))}
      (D.compactStabilizer x) ∧
      IsOpen (D.compactStabilizer x : Set (rationalPoints G)) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  refine ⟨⟨⟨?_,compact_fixer h x⟩,?_⟩,Subgroup.isOpen_mono (strict_compact_le h x 0)
    (h.level.isOpen x 0)⟩
  · rw [compact_eq]
    exact inf_le_left
  intro K hk
  rw [compact_eq]
  exact le_inf hk.1 (compactSubgroup_le_rationalCommonNormKernel G K hk.2)

end CuspidalInduction.RootMotion.Actual
