import Langlands.Stabilization.Geometric.Descent.LocalizedCentralizer
import Langlands.Stabilization.Geometric.Descent.DescendantHeight
import Langlands.GroupScheme.Derived.CentralIntersectionReduction
import Langlands.GroupScheme.RelativeSelfNormalizerProof

/-! # Localization of the inverse image of the neutral centralizer -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme GroupScheme.IdentityComponent Descent

namespace Descent

open SubgroupFunctor

private theorem represents_comap_iso {S : Scheme.{u}}
    {M N G G' Q Q' : GroupScheme S}
    {j : M ⟶ G} {n : N ⟶ Q} {q : G ⟶ Q} {q' : G' ⟶ Q'}
    (e : G ≅ G') (f : Q ≅ Q') (he : e.hom ≫ q' = q ≫ f.hom)
    (hj : ((range n).comap q).IsRepresentedBy j) :
    ((range (n ≫ f.hom)).comap q').IsRepresentedBy (j ≫ e.hom) := by
  refine ⟨?_, ?_⟩
  · have : Mono j.hom.hom := hj.1
    have : IsIso e.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso e).hom)
    change Mono (j.hom.hom ≫ e.hom.hom.hom)
    infer_instance
  ext T x
  have key (y : T ⟶ G.X) :
      y ≫ e.hom.hom.hom ∈ (range (j ≫ e.hom)).carrier T ↔
        y ≫ e.hom.hom.hom ∈ ((range (n ≫ f.hom)).comap q').carrier T := by
    rw [mem_range_comp_iso_iff, hj.2, mem_comap, mem_comap, Category.assoc,
      ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, ← Category.assoc, mem_range_comp_iso_iff]
  have h := key (x ≫ e.inv.hom.hom)
  rwa [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id] at h

end Descent

namespace ComponentLocalization

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    {C D M : Component F} {C' D' M' : Component K}
    (l : ComponentLocalization C C') (m : ComponentLocalization D D')
    (b : ComponentLocalization M M')

/-- The neutral centralizer commutes with both scalar extension and the
choice of component coordinates. -/
theorem range_extendHom_neutralι (x : D.points) :
    SubgroupFunctor.range (m.extendHom (neutralι D.reductive x)) =
      SubgroupFunctor.range (neutralι D'.reductive (m.onPoints x)) := by
  let B := fullCentralizer D.reductive x
  let B' := fullCentralizer D'.reductive (m.onPoints x)
  have hr := m.centralizer_represents x B.represents
  let e := baseChangeIso B.group (algebraMap F K)
  let f := hr.identityComponentIso B'.represents
  have he : e.hom ≫ identityComponentι _ =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (identityComponentι B.group) :=
    baseChangeIso_hom_identityComponentι B.group (algebraMap F K)
  have hf : f.hom ≫ neutralι D'.reductive (m.onPoints x) =
      identityComponentι _ ≫ m.extendHom B.hom :=
    hr.identityComponentIso_hom_comp B'.represents
  have h : (e ≪≫ f).hom ≫ neutralι D'.reductive (m.onPoints x) =
      m.extendHom (neutralι D.reductive x) := by
    rw [Iso.trans_hom, Category.assoc, hf, ← Category.assoc, he]
    unfold extendHom neutralι
    rw [Functor.map_comp, Category.assoc]
  rw [← h, SubgroupFunctor.range_iso_comp]

theorem represents_localDescendant (s : C.points) (q : C.G ⟶ D.G) (q' : C'.G ⟶ D'.G)
    (hq : l.iso.hom ≫ q' =
      (GroupScheme.baseChange (algebraBaseMap F K)).map q ≫ m.iso.hom)
    (j : M.G ⟶ C.G)
    (hj : (SubgroupFunctor.range (descendantι D.reductive (rationalPoints.map q s) q)).IsRepresentedBy j) :
    (SubgroupFunctor.range (descendantι D'.reductive (rationalPoints.map q' (l.onPoints s)) q')).IsRepresentedBy
      (b.mapHom l j) := by
  have hmap : q' = l.mapHom m q := by
    apply (cancel_epi l.iso.hom).mp
    rw [hq, mapHom, Iso.hom_inv_id_assoc]
  have hx : rationalPoints.map q' (l.onPoints s) = m.onPoints (rationalPoints.map q s) := by
    rw [hmap, mapHom_onPoints]
  rw [hx, range_descendantι, ← m.range_extendHom_neutralι]
  rw [range_descendantι] at hj
  have hb := hj.baseChange (algebraBaseMap F K)
  rw [SubgroupFunctor.comap_baseChange, ← SubgroupFunctor.range_baseChangeHom] at hb
  exact represents_precomp_iso (represents_comap_iso l.iso m.iso hq hb) b.iso.symm

private theorem represents_localDescendant_index {I : Type} (Y : I → Component K)
    {a a' : I} (m' : ComponentLocalization D (Y a')) (s : C.points) (q : C.G ⟶ D.G)
    (q' : C'.G ⟶ (Y a).G) (e : a = a')
    (hq : l.iso.hom ≫ q' ≫ eqToHom (congrArg (fun k => (Y k).G) e) =
      (GroupScheme.baseChange (algebraBaseMap F K)).map q ≫ m'.iso.hom)
    (j : M.G ⟶ C.G)
    (hj : (SubgroupFunctor.range (descendantι D.reductive (rationalPoints.map q s) q)).IsRepresentedBy j) :
    (SubgroupFunctor.range (descendantι (Y a).reductive
      (rationalPoints.map q' (l.onPoints s)) q')).IsRepresentedBy (b.mapHom l j) := by
  subst a'
  rw [eqToHom_refl, Category.comp_id] at hq
  exact l.represents_localDescendant m' b s q q' hq j hj

end ComponentLocalization

namespace Descent.GlobalDescendant

open Global

variable {F : Type u} [Field F] [NumberField F] {G Q H : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points} (E : GlobalDescendant q s H l)

theorem inclusion_represents :
    (SubgroupFunctor.range (descendantι (Q.component (q.index i)).reductive
      (rationalPoints.map (q.map i) s) (q.map i))).IsRepresentedBy E.inclusion :=
  represents_precomp_iso ⟨(descendantι_closed _ _ _).mono_overHom, rfl⟩ E.iso

/-- Local models of the actual inverse images of the neutral centralizers
at all places of the finite set. -/
def localDescendant (S : Finset (Place F)) :
    LocalDescendant q (q.quotientAt S i s) (H.indices S l) where
  map v := ((H.localization v.val).component l).mapHom
    ((G.localization v.val).component i) E.inclusion
  represents v := by
    obtain ⟨e, he⟩ := q.localizes v.val i
    exact ComponentLocalization.represents_localDescendant_index
      ((G.localization v.val).component i) ((H.localization v.val).component l)
      (Q.localGroup v.val).component ((Q.localization v.val).component (q.index i)) s
      (q.map i) ((q.localExtension v.val).map ((G.localization v.val).index i))
      e he E.inclusion E.inclusion_represents

theorem isLocalization (S : Finset (Place F)) : E.IsLocalization (E.localDescendant S) := by
  intro v
  simp only [localDescendant, ComponentLocalization.mapHom, Iso.hom_inv_id_assoc]

end Descent.GlobalDescendant

end Langlands.Stabilization.Geometric
