import Langlands.Representation.CuspidalInduction.ZeroVertex
import Langlands.Geometry.Building.BuildingFacetPartition

/-! At zero the two filtration groups are constant on each actual facet. -/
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
open CuspidalInduction.Cover

open ValuationBuildingData AffineRootSystem Langlands.BruhatTits.IntegralModels
variable {C : BuildingFacet D.toValuationBuildingData} {x y : D.ReducedBuilding}

theorem zero_facet (hx : x ∈ C.val) (hy : y ∈ C.val) :
    weak h x 0 = weak h y 0 ∧ strict h x 0 = strict h y 0 := by
  obtain ⟨g,_,⟨z,rfl⟩,e⟩ := C.property
  rw [e] at hx hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  have rel : facetRel D.affineRoots a b := by
    change b ∈ facet D.affineRoots a
    rwa [facet_eq_of_mem ha]
  exact translated_const h g (List.mem_singleton.mpr rfl) ((zero_cell h).mpr rel)

include h in
theorem other_facet (hx : x ∈ C.val) (B : BuildingFacet D.toValuationBuildingData)
    (ne : B ≠ C) : ∃ y ∈ B.val, x ≠ y := by
  obtain ⟨g,_,⟨z,rfl⟩,e⟩ := B.property
  have hm : D.translatedApartmentMap g z ∈ B.val := by
    rw [e]
    exact ⟨z,mem_facet_self _ _,rfl⟩
  refine ⟨_,hm,fun eq => ne (Subtype.ext ?_)⟩
  exact B.property.eq_of_mem_mem _ h.data.apartment C.property (eq.symm ▸ hm) hx

end CuspidalInduction.RootMotion.Actual
