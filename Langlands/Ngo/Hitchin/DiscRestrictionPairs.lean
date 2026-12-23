import Langlands.Ngo.Hitchin.DiscRestriction

/-! # Direct restrictions of torsors and equivariant maps -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)

/-- Direct pullback from the original base compared with iterated pullback. -/
def torsorComparison (P : FppfTorsor G) :
    (reindex G i).obj (P.pullback U.hom) ≅ P.pullback K.hom :=
  asIso (show (reindex G i).obj (P.pullback U.hom) ⟶ P.pullback K.hom from
    P.pullbackComparison U.hom i.left K.hom (Over.w i))

@[reassoc] lemma torsorComparison_fst (P : FppfTorsor G) :
    (torsorComparison i P).hom.iso.hom.left ≫ Limits.pullback.fst P.X.hom K.hom =
      FppfTorsor.projection G i (P.pullback U.hom) ≫ Limits.pullback.fst P.X.hom U.hom :=
  P.pullbackComparison_hom_fst U.hom i.left K.hom (Over.w i)

lemma torsorComparison_comp {X Y W : Over S} (f : X ⟶ Y) (g : Y ⟶ W) (P : FppfTorsor G) :
    (reindex G f).map (torsorComparison g P).hom ≫ (torsorComparison f P).hom =
      (reindexCompHom G f g (P.pullback W.hom)) ≫ (torsorComparison (f ≫ g) P).hom := by
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · change (((reindex G f).map (torsorComparison g P).hom).iso.hom.left ≫
      (torsorComparison f P).hom.iso.hom.left) ≫ Limits.pullback.fst P.X.hom X.hom =
      ((reindexCompHom G f g (P.pullback W.hom)).iso.hom.left ≫
        (torsorComparison (f ≫ g) P).hom.iso.hom.left) ≫ Limits.pullback.fst P.X.hom X.hom
    rw [Category.assoc, Category.assoc, torsorComparison_fst, torsorComparison_fst,
      reindex_map_projection_assoc, torsorComparison_fst, reindexComp_projection_assoc]
  · exact (Over.w _).trans (Over.w _).symm

/-- The restriction comparisons for an actual torsor. -/
def torsorRestrictions (P : FppfTorsor G) : Restrictions (pseudofunctor G) where
  obj X := P.pullback X.hom
  cmp f := torsorComparison f P
  comp {X Y W} f g := by
    change (reindexComp G f g).inv.app (P.pullback W.hom) ≫
      (reindex G f).map (torsorComparison g P).hom ≫ (torsorComparison f P).hom =
        (torsorComparison (f ≫ g) P).hom
    rw [torsorComparison_comp]
    exact ((reindexComp G f g).app _).inv_hom_id_assoc _

/-- Lift the comparison of torsors to the associated equivariant maps. -/
def pairComparison (P : QuotientObject G Z) :
    (QuotientObject.reindex G Z i).obj ((QuotientObject.pullbackFunctor G Z U.hom).obj P) ≅
    (QuotientObject.pullbackFunctor G Z K.hom).obj P := by
  refine (Groupoid.isoEquivHom _ _).symm (QuotientObject.homMk G Z
    (torsorComparison i P.P).hom ?_)
  erw [QuotientObject.restrict_fst G Z i ((QuotientObject.pullbackFunctor G Z U.hom).obj P)]
  change _ ≫ (P.a.pullback K.hom).hom.left ≫ _ =
    _ ≫ (P.a.pullback U.hom).hom.left ≫ _
  rw [EquivariantMap.pullback_fst, EquivariantMap.pullback_fst, torsorComparison_fst_assoc]
  rfl

/-- The restriction comparisons for a torsor with a section of its associated space. -/
def pairRestrictions (P : QuotientObject G Z) :
    Restrictions (QuotientObject.pseudofunctor G Z) where
  obj X := (QuotientObject.pullbackFunctor G Z X.hom).obj P
  cmp f := pairComparison f P
  comp {X Y W} f g := by
    change (QuotientObject.reindexComp G Z f g).inv.app
      ((QuotientObject.pullbackFunctor G Z W.hom).obj P) ≫
      (QuotientObject.reindex G Z f).map (pairComparison g P).hom ≫ (pairComparison f P).hom =
        (pairComparison (f ≫ g) P).hom
    apply ((QuotientObject.reindexComp G Z f g).app _).inv_comp_eq.mpr
    exact QuotientObject.Hom.ext (torsorComparison_comp f g P.P)

/-- Restrict a framed global torsor directly to one branch. -/
def directTorsor (P : FppfTorsor G) {I : Fiber G U} (g : I ⟶ P.pullback U.hom) :
    StructuredArrow ((reindex G i).obj I) (reindex G j) :=
  StructuredArrow.mk (Y := P.pullback D.hom)
    ((reindex G i).map g ≫ (torsorComparison i P).hom ≫ (torsorComparison j P).inv)

/-- Restrict a framed pair directly to one branch. -/
def directPair (P : QuotientObject G Z) {A : QuotientObject.Fiber G Z U}
    (f : A ⟶ (QuotientObject.pullbackFunctor G Z U.hom).obj P) :
    StructuredArrow ((QuotientObject.reindex G Z i).obj A) (QuotientObject.reindex G Z j) :=
  StructuredArrow.mk (Y := (QuotientObject.pullbackFunctor G Z D.hom).obj P)
    ((QuotientObject.reindex G Z i).map f ≫ (pairComparison i P).hom ≫ (pairComparison j P).inv)

lemma directPair_hom (P : QuotientObject G Z) {A : QuotientObject.Fiber G Z U}
    (f : A ⟶ (QuotientObject.pullbackFunctor G Z U.hom).obj P) :
    (directPair i j P f).hom.e = (directTorsor i j P.P f.e).hom := by
  change (reindex G i).map f.e ≫ (torsorComparison i P.P).hom ≫
    (pairComparison j P).inv.e = (reindex G i).map f.e ≫
      (torsorComparison i P.P).hom ≫ (torsorComparison j P.P).inv
  have h : (pairComparison j P).inv.e = (torsorComparison j P.P).inv := by
    apply (cancel_mono (torsorComparison j P.P).hom).mp
    rw [Iso.inv_hom_id]
    exact congrArg (fun v => v.e) (pairComparison j P).inv_hom_id
  rw [h]

lemma pair_transition (P : QuotientObject G Z) :
    ((SectionPatch.toComma G Z i j).obj ((QuotientObject.restrictPatch G Z i j).obj P)).hom ≫
      (pairComparison j P).hom = (pairComparison i P).hom := by
  exact QuotientObject.Hom.ext (restrictPatch_e_comparison G i j P.P)

end Langlands.Ngo.Hitchin.DiscFrames
