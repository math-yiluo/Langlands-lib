import Langlands.Representation.CuspidalInduction.ZeroFacet
import Langlands.Representation.CuspidalInduction.KPChart

/-! The connected fixer and the neutral integral model on the specified
facet use exactly the weak zero group of this chart. -/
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
    {D : KPBuildingDatum G} (h : ChartData D.base)
    (d : D.SatisfiesGroupAxioms) (pr : PrasadRationalStatement.{u})
open Langlands.BruhatTits.IntegralModels
variable {C : BuildingFacet D.base.toValuationBuildingData} {x : D.base.ReducedBuilding}

include d pr

theorem weak_zero (x : D.base.ReducedBuilding) :
    weak h x 0 = Connected.K D.base x := by
  apply ((pr F G D.base.isConnectedReductive D d).1 x).2.1
  obtain ⟨g,a,rfl⟩ := D.base.exists_smul_apartmentMap x
  refine ⟨g,a,rfl,?_⟩
  rw [← (weak_conjugate h g _ 0).eq_map,weak_chart,(Z h).moyPrasad_zero]

theorem weak_facet (hx : x ∈ C.val) :
    (D.models.facetModels.model C).neutral.integralPoints = weak h x 0 := by
  refine ((pr F G D.base.isConnectedReductive D d).2.1 (BuildingModelIndex.ofFacet C)).trans ?_
  apply le_antisymm
  · exact le_trans (iInf₂_le x hx) (weak_zero h d pr x).ge
  refine le_iInf₂ fun y hy => ?_
  exact (zero_facet h hx hy).1.le.trans (weak_zero h d pr y).le

end CuspidalInduction.RootMotion.Actual
