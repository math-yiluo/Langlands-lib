import Langlands.Representation.CuspidalInduction.KPProducts
import Langlands.Geometry.Building.PrasadRationalStatement
import Langlands.Geometry.Building.CommonApartmentConstruction
import Langlands.BruhatTits.RationalPoints.BoundedSubgroupNormKernel

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.KP
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : KPBuildingDatum G} (h : D.SatisfiesGroupAxioms)

include h

theorem transport (pr : PrasadRationalStatement.{u})
    (inj : Function.Injective D.base.apartmentMap) : Connected.Transport D.base := by
  have P := pr F G D.base.isConnectedReductive D h
  refine ⟨inj,h.building.normalizerApartmentStabilizer,
    D.realization.exists_isApartment_mem_mem h.building.isBuilding,?_,?_⟩
  · intro x
    exact ((P.1 _).2.1 _ (D.base.isParahoricAt_apartmentMap x)).symm
  intro A B ha hb
  obtain ⟨g,_,eq,h₀,hfix⟩ := (P.2.2 A B ha hb).1
  exact ⟨g,eq,fun x hx => (Connected.belongs D.base).mpr
    ⟨h₀,D.base.apartment.mem_pointwiseFixer.mp hfix x hx⟩⟩

theorem bounded (x : D.base.ReducedBuilding) :
    IsCompact (D.base.compactStabilizer x : Set (rationalPoints G)) := by
  let _ : Smooth G.X.hom := D.base.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have c := (h.boundedSubgroups x).2.isCompact_closure G.X
  exact c.of_isClosed_subset
    ((D.base.compactStabilizer x).isClosed_of_isOpen (h.boundedSubgroups x).1) subset_closure

end CuspidalInduction.RootMotion.KP
