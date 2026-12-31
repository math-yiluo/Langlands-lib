import Langlands.Representation.CuspidalInduction.CoverIndex
import Langlands.Representation.CuspidalInduction.CompactStabilizerInclusion
import Langlands.Representation.CuspidalInduction.UnionDepth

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

open CuspidalInduction.Cover
universe v w z a b
variable {E : Type v} [Group E] [TopologicalSpace E] {q : E →* rationalPoints G}
    [IsTopologicalGroup E] [T2Space E] (ext : Extension q)

abbrev above (q : E →* rationalPoints G) (x : D.ReducedBuilding) :=
  (MulAction.stabilizer (rationalPoints G) x).comap q

abbrev aboveCompact (q : E →* rationalPoints G) (x : D.ReducedBuilding) :=
  (D.compactStabilizer x).comap q

theorem above_sub (q : E →* rationalPoints G) (x : D.ReducedBuilding) :
    aboveCompact q x ≤ above q x := Subgroup.comap_mono (compact_sub D x)

theorem above_move (q : E →* rationalPoints G) (g : E) (x : D.ReducedBuilding) :
    MovesGroup g (aboveCompact q x) (aboveCompact q (q g • x)) := by
  intro k
  change q k ∈ D.compactStabilizer x ↔ q (g*k*g⁻¹) ∈ D.compactStabilizer (q g • x)
  rw [map_mul,map_mul,map_inv]
  exact compact_conjugate D (q g) x (q k)

include ext in
theorem above_norm (K : Subgroup E) (cp : IsCompact (K : Set E)) :
    K ≤ (rationalCommonNormKernel G).comap q :=
  Subgroup.map_le_iff_le_comap.mp
    (compactSubgroup_le_rationalCommonNormKernel G (K.map q) (cp.image ext.cont))

variable (idx : (rationalCommonNormKernel G ⊔ Subgroup.center (rationalPoints G)).FiniteIndex)
    (fg : ZCompact.AlmostFG (Subgroup.center (rationalPoints G)))
include h ext idx fg

theorem above_index (x : D.ReducedBuilding) :
    ((aboveCompact q x ⊔ Subgroup.center E).comap (above q x).subtype).FiniteIndex := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have bd : CompactModulo (Subgroup.center E) (above q x : Set E) :=
    lift_mod_center ext fg (bounded_point h idx x)
  exact bd.finite_index ((h.level.openStab x).preimage ext.cont)
    (upstairs_maximal h ext x).2 (above_sub q x)
    (fun _ he => center_fixes D x (project_center ext.onto he))

end CuspidalInduction.RootMotion.Actual
