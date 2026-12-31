import Langlands.Representation.CuspidalInduction.ZeroOccurrence
import Langlands.Representation.CuspidalInduction.CutArrangement
import Langlands.Representation.CuspidalInduction.CutGroups

/-! Original affine-root facets, with no cuts at positive depth.
A nonzero strict fixed vector forces its facet to be a singleton. -/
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

open ValuationBuildingData AffineRootSystem
variable {κ : Type*} [Field κ] {E : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E]
    {q : E →* rationalPoints G} {ext : Extension q}
    {A : SmoothRep κ E} {O : Set (D.ReducedBuilding × Submodule κ A)}
    {χ : q.ker →* κˣ} {j : At (strict h) q 0}

theorem vertex_of_strict {x : D.ReducedBuilding}
    (uniq : ∀ y : D.ReducedBuilding, strict h x 0 = strict h y 0 → x = y) :
    D.IsVertex x := by
  obtain ⟨g,a,rfl⟩ := D.exists_smul_apartmentMap x
  refine ⟨g,a,rfl,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (mem_facet_self _ _))⟩
  intro b hb
  have e := (translated_const h g (List.mem_singleton.mpr rfl) ((zero_cell h).mpr hb)).2
  exact (h.tr.injective (MulAction.injective g (uniq _ e))).symm

theorem zero_vertex (made : Constructed h ext A O) (gen : Genuine χ A.representation)
    (occ : Present (K := strict h) j A.representation)
    (x : D.ReducedBuilding) (nz : Occurs A.representation (j.restrict.lift x).range) :
    D.IsVertex x := by
  obtain ⟨v,nv,hx⟩ := nz
  apply vertex_of_strict h
  intro y e
  by_contra ne
  apply nv
  apply made.zero_disjoint gen occ ne hx
  intro g
  obtain ⟨a,ha⟩ := g.property
  let b : strict h x 0 := ⟨a.val,by rw [e]; exact a.property⟩
  exact hx ⟨g.val,⟨b,(j.restrict.overlap a b rfl).trans ha⟩⟩

end CuspidalInduction.RootMotion.Actual
