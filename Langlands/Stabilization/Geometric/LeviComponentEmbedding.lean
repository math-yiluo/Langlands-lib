import Langlands.Stabilization.Geometric.Descent.DescendantHeight
import Langlands.Stabilization.Geometric.LeviOrbitProduct
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Levi inclusions on components and height subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.GlobalLeviEmbedding

attribute [local instance] Component.pointTopology GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G}
    (m : GlobalLeviEmbedding M G) (V : Finset (Place F)) (i : M.Index)

/-- The localized Levi map with codomain indexed by the global image. -/
def atComponent (v : Place F) :
    ((M.localGroup v).component ((M.localization v).index i)).G ⟶
      ((G.localGroup v).component ((G.localization v).index (m.index i))).G :=
  (m.localLevi v).map ((M.localization v).index i) ≫
    eqToHom (congrArg (fun j => ((G.localGroup v).component j).G) (m.localizes v i).choose)

theorem atComponent_eq (v : Place F) :
    ((M.localization v).component i).iso.hom ≫ m.atComponent i v =
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map (m.map i) ≫
      ((G.localization v).component (m.index i)).iso.hom := (m.localizes v i).choose_spec

private theorem closed_map {K : Type u} [Field K] {L H : GroupScheme (Spec (CommRingCat.of K))}
    {j : L ⟶ H} (hj : IsLeviIn j) : IsClosedImmersion j.hom.hom.left := by
  obtain ⟨P,p,l,hp,hl,rfl⟩ := hj
  have : IsClosedImmersion l.hom.hom.left := hl.isClosedSubgroup
  have : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
  change IsClosedImmersion (l.hom.hom.left ≫ p.hom.hom.left)
  infer_instance

theorem closed_atComponent (v : Place F) :
    IsClosedEmbedding (rationalPoints.map (m.atComponent i v)) := by
  let C := (M.localGroup v).component ((M.localization v).index i)
  let D := (G.localGroup v).component ((G.localization v).index (m.index i))
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := D.reductive.isAffineHom
  let := isAffine_of_isAffineHom D.G.X.hom
  let f := (m.localLevi v).map ((M.localization v).index i)
  let e := eqToHom (congrArg (fun j => ((G.localGroup v).component j).G) (m.localizes v i).choose)
  have : IsClosedImmersion f.hom.hom.left := closed_map ((m.localLevi v).levi _)
  have : IsIso e.hom.hom.left := Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) e
  have : IsClosedImmersion (m.atComponent i v).hom.hom.left := by
    change IsClosedImmersion (f.hom.hom.left ≫ e.hom.hom.left)
    infer_instance
  exact isClosedEmbedding_rationalPointMap (AtPlace F v) (m.atComponent i v).hom.hom

/-- The finite product of the local homomorphisms on the indicated components. -/
def componentMap : M.ComponentPoints V (M.indices V i) →*
    G.ComponentPoints V (G.indices V (m.index i)) :=
  MonoidHom.pi fun v : V => (rationalPoints.map (m.atComponent i v.val)).comp
    (Pi.evalMonoidHom _ v)

theorem closed_componentMap : IsClosedEmbedding (m.componentMap V i) :=
  IsClosedEmbedding.piMap fun v : V => m.closed_atComponent i v.val

theorem componentMap_rational (x : (M.component i).points) :
    m.componentMap V i (M.rationalAt V i x) =
      G.rationalAt V (m.index i) (rationalPoints.map (m.map i) x) := by
  funext v
  change rationalPoints.map (m.atComponent i v.val) (rationalPoints.map
    ((M.localization v.val).component i).iso.hom (rationalExtend F (AtPlace F v.val) _ x)) =
    rationalPoints.map ((G.localization v.val).component (m.index i)).iso.hom
      (rationalExtend F (AtPlace F v.val) _ (rationalPoints.map (m.map i) x))
  rw [rationalExtend_map]
  have h := congrArg (fun j => rationalPoints.map j (rationalExtend F (AtPlace F v.val) _ x))
    (m.atComponent_eq i v.val)
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h

theorem local_height (v : Place F)
    (x : ((M.localGroup v).component ((M.localization v).index i)).points) :
    (G.localHeight (m.index i) v (rationalPoints.map (m.atComponent i v) x)).toAdd =
      realCharacterDualMap F _ _ (m.map i) (M.localHeight i v x).toAdd := by
  let := (G.component (m.index i)).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component (m.index i)).G.X.hom
  let := (M.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (M.component i).G.X.hom
  let a := ((M.localization v).component i).toPlacePoints x
  change characterLog F (G.component (m.index i)).G (ofPlace F _ v
    (((G.localization v).component (m.index i)).toPlacePoints
      (rationalPoints.map (m.atComponent i v) x))) =
    realCharacterDualMap F _ _ _ (characterLog F (M.component i).G (ofPlace F _ v a))
  rw [← characterLog_map]
  erw [ComponentLocalization.toPlacePoints_map _ _ _ _ (m.atComponent_eq i v) x]
  apply congrArg (characterLog F (G.component (m.index i)).G)
  apply ext_atPlace
  intro w
  rw [atPlace_map]
  by_cases hw : w = v
  · subst w; rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
  · rw [atPlace_ofPlace_of_ne _ _ _ _ hw, atPlace_ofPlace_of_ne _ _ _ _ hw, map_one]

theorem height_componentMap (x : M.ComponentPoints V (M.indices V i)) :
    (G.height V (m.index i) (m.componentMap V i x)).toAdd =
      realCharacterDualMap F _ _ (m.map i) (M.height V i x).toAdd := by
  change (∏ v : V, G.localHeight (m.index i) v.val (m.componentMap V i x v)).toAdd =
    realCharacterDualMap F _ _ _ (∏ v : V, M.localHeight i v.val (x v)).toAdd
  rw [toAdd_prod, toAdd_prod, map_sum]
  exact Finset.sum_congr rfl fun v _ => m.local_height i v.val (x v)

variable {m V} (c : m.Center Z W) (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)

include hv c in
theorem Center.map_mem (x : W.domain V (M.indices V i)) :
    m.componentMap V i x.val ∈ Z.domain V (G.indices V (m.index i)) := by
  obtain ⟨x,hx⟩ := x
  rw [W.domain_indices hv] at hx
  rw [Z.domain_indices hv]
  obtain ⟨a,ha⟩ := hx
  change realCharacterDualMap F _ _ (W.embed i) a = (M.height V i x).toAdd at ha
  refine ⟨realCharacterDualMap F _ _ c.iso.hom a, ?_⟩
  change realCharacterDualMap F _ _ (Z.embed (m.index i))
    (realCharacterDualMap F _ _ c.iso.hom a) = (G.height V (m.index i) (m.componentMap V i x)).toAdd
  rw [m.height_componentMap, ← ha, realCharacterDualMap_comp_apply,
    realCharacterDualMap_comp_apply, c.respects i]

/-- The map on height subgroups uses the specified comparison of central tori. -/
def Center.heightMap : W.domain V (M.indices V i) →* Z.domain V (G.indices V (m.index i)) :=
  ((m.componentMap V i).comp (W.domain V _).subtype).codRestrict _ (c.map_mem i hv)

include c hv in
theorem Center.closed_heightMap : IsClosedEmbedding (c.heightMap i hv) := by
  have h : IsClosedEmbedding ((Z.domain V (G.indices V (m.index i))).subtype ∘ c.heightMap i hv) :=
    (m.closed_componentMap V i).comp (OrbitalLift.closed_domain W V _).isClosedEmbedding_subtypeVal
  exact (OrbitalLift.closed_domain Z V _).isClosedEmbedding_subtypeVal.of_comp_iff.mp h

end Langlands.Stabilization.Geometric.GlobalLeviEmbedding
