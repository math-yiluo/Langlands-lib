import Langlands.Stabilization.Geometric.Descent.GlobalDescendant
import Langlands.Global.AdelicIwasawaHeight

/-! # Heights and central embeddings under localization of a descendant -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)}

theorem GlobalCentralTorus.domain_indices (Z : GlobalCentralTorus G)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (i : G.Index) :
    Z.domain S (G.indices S i) = Z.componentDomain S i := by
  have key (j : G.Index) (h : G.indices S j = G.indices S i) :
      (h ▸ Z.componentDomain S j : Subgroup (G.ComponentPoints S (G.indices S i))) =
        Z.componentDomain S i := by
    obtain rfl := G.oneToOne S hS h
    rfl
  exact key _ (G.onto S _).choose_spec

theorem ComponentLocalization.toPlacePoints_map {v : Place F}
    {C C' : Component F} {D D' : Component (AtPlace F v)}
    (l : ComponentLocalization C D) (m : ComponentLocalization C' D')
    (f : C.G ⟶ C'.G) (g : D.G ⟶ D'.G)
    (h : l.iso.hom ≫ g =
      (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map f ≫ m.iso.hom)
    (x : D.points) :
    m.toPlacePoints (rationalPoints.map g x) =
      affinePointsTarget C.G f (placeCompletion F v) (l.toPlacePoints x) := by
  have he : g ≫ m.iso.inv =
      l.iso.inv ≫ (GroupScheme.baseChange (baseMap F (AtPlace F v))).map f := by
    apply (cancel_epi l.iso.hom).mp
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  have hx : rationalPoints.map m.iso.inv (rationalPoints.map g x) =
      rationalPoints.map ((GroupScheme.baseChange (baseMap F (AtPlace F v))).map f)
        (rationalPoints.map l.iso.inv x) := by
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, he]
  let a := CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom
  change C'.G.affinePointMap a ((baseChangeCoeffEquiv F (AtPlace F v) C'.G)
    (rationalPoints.map m.iso.inv (rationalPoints.map g x))) =
      affinePointsTarget C.G f (placeCompletion F v)
        (C.G.affinePointMap a ((baseChangeCoeffEquiv F (AtPlace F v) C.G)
          (rationalPoints.map l.iso.inv x)))
  rw [hx, baseChangeCoeffEquiv_map]
  exact DFunLike.congr_fun (affinePointsTarget_naturality C.G f
    a) ((baseChangeCoeffEquiv F (AtPlace F v) C.G) (rationalPoints.map l.iso.inv x))

namespace Descent.GlobalDescendant

variable {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points}

/-- The localized maps form the base change of the global inclusion in
the chosen component coordinates. -/
def IsLocalization (E : GlobalDescendant q s H l)
    (d : LocalDescendant q (q.quotientAt S i s) (H.indices S l)) : Prop :=
  ∀ v : S, ((H.localization v.val).component l).iso.hom ≫ d.map v =
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v.val))).map E.inclusion ≫
      ((G.localization v.val).component i).iso.hom

variable {E : GlobalDescendant q s H l}
    {d : LocalDescendant q (q.quotientAt S i s) (H.indices S l)}
    (h : E.IsLocalization d)

include h

theorem IsLocalization.localHeight (v : S)
    (x : ((H.localGroup v.val).component (H.indices S l v)).points) :
    (G.localHeight i v.val (rationalPoints.map (d.map v) x)).toAdd =
      realCharacterDualMap F (H.component l).G (G.component i).G E.inclusion
        (H.localHeight l v.val x).toAdd := by
  let _ := (G.component i).reductive.isAffineHom
  let _ := isAffine_of_isAffineHom (G.component i).G.X.hom
  let _ := (H.component l).reductive.isAffineHom
  let _ := isAffine_of_isAffineHom (H.component l).G.X.hom
  change characterLog F (G.component i).G (ofPlace F (G.component i).G v.val
    (((G.localization v.val).component i).toPlacePoints (rationalPoints.map (d.map v) x))) =
    realCharacterDualMap F _ _ _ (characterLog F (H.component l).G
      (ofPlace F (H.component l).G v.val (((H.localization v.val).component l).toPlacePoints x)))
  rw [← characterLog_map]
  erw [ComponentLocalization.toPlacePoints_map _ _ _ _ (h v) x]
  apply congrArg (characterLog F (G.component i).G)
  apply ext_atPlace
  intro w
  rw [atPlace_map]
  by_cases hw : w = v.val
  · subst w
    rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
  · rw [atPlace_ofPlace_of_ne _ _ _ _ hw, atPlace_ofPlace_of_ne _ _ _ _ hw, map_one]

theorem IsLocalization.height (x : H.ComponentPoints S (H.indices S l)) :
    (G.height S i (d.inclusion x)).toAdd =
      realCharacterDualMap F (H.component l).G (G.component i).G E.inclusion
        (H.height S l x).toAdd := by
  change (∏ v : S, G.localHeight i v.val (d.inclusion x v)).toAdd =
    realCharacterDualMap F _ _ _ (∏ v : S, H.localHeight l v.val (x v)).toAdd
  rw [toAdd_prod, toAdd_prod, map_sum]
  exact Finset.sum_congr rfl fun v _ => h.localHeight v (x v)

variable {Z : GlobalCentralTorus H} {e : Z.Z.toGrp ≅ q.globalKernel.Z.toGrp}
    (he : Z.embed l ≫ E.inclusion = e.hom ≫ q.globalKernel.embed i)

include he

theorem IsLocalization.mem_domain
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (x : Z.domain S (H.indices S l)) :
    d.inclusion x.val ∈ q.globalKernel.domain S (G.indices S i) := by
  obtain ⟨x, hx⟩ := x
  rw [Z.domain_indices hS] at hx
  rw [q.globalKernel.domain_indices hS]
  obtain ⟨a, ha⟩ := hx
  change realCharacterDualMap F _ _ (Z.embed l) a = (H.height S l x).toAdd at ha
  refine ⟨realCharacterDualMap F _ _ e.hom a, ?_⟩
  change realCharacterDualMap F _ _ (q.globalKernel.embed i)
    (realCharacterDualMap F _ _ e.hom a) = (G.height S i (d.inclusion x)).toAdd
  rw [h.height, ← ha, realCharacterDualMap_comp_apply, realCharacterDualMap_comp_apply, he]

theorem IsLocalization.respects (v : S) :
    (Z.localTorus v.val).embed (H.indices S l v) ≫ d.map v =
      ((Z.identify v.val).symm ≪≫
        (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v.val))).mapIso e ≪≫
        q.globalKernel.identify v.val).hom ≫
          (q.globalKernel.localTorus v.val).embed (G.indices S i v) := by
  change (Z.localTorus v.val).embed ((H.localization v.val).index l) ≫ d.map v =
    ((Z.identify v.val).inv ≫ _ ≫ _) ≫ (q.globalKernel.localTorus v.val).embed
      ((G.localization v.val).index i)
  apply (cancel_epi (Z.identify v.val).hom).mp
  rw [← Category.assoc, Z.localizes, Category.assoc, h v, ← Category.assoc,
    ← Functor.map_comp, he, Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, q.globalKernel.localizes, Functor.mapIso_hom]

end Descent.GlobalDescendant

end Langlands.Stabilization.Geometric
