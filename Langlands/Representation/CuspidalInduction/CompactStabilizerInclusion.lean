import Langlands.Representation.CuspidalInduction.PointQuotient

/-! The maximal compact subgroup fixes the point. -/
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

theorem compact_sub (D : ParahoricBuildingData G) (x : D.ReducedBuilding) :
    D.compactStabilizer x ≤ MulAction.stabilizer (rationalPoints G) x := by
  rw [compact_eq]
  exact inf_le_left

end CuspidalInduction.RootMotion.Actual
