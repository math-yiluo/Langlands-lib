import Langlands.Ngo.Hitchin.DiscRestrictionPairs

/-! # Evaluation of a framed modification on the puncture -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D)

/-- A point of the open torsor over the puncture as a section of its reindexing. -/
def punctureLift {I : Fiber G U} (s : Over.mk i.left ⟶ I.X) :
    Over.mk (𝟙 K.left) ⟶ ((reindex G i).obj I).X :=
  Over.homMk (Limits.pullback.lift s.left (𝟙 K.left) ((Over.w s).trans (Category.id_comp _).symm))
    (Limits.pullback.lift_snd _ _ _)

@[reassoc] lemma punctureLift_fst {I : Fiber G U} (s : Over.mk i.left ⟶ I.X) :
    (punctureLift i (I := I) s).left ≫ FppfTorsor.projection G i I = s.left :=
  Limits.pullback.lift_fst _ _ _

/-- Evaluate the transition of a torsor modification at a puncture point. -/
def through {I : Fiber G U} {P : Fiber G D}
    (f : (reindex G i).obj I ⟶ (reindex G j).obj P) (s : Over.mk i.left ⟶ I.X) :
    Over.mk j.left ⟶ P.X := by
  let t := punctureLift i (I := I) s ≫ f.iso.hom
  refine Over.homMk (t.left ≫ FppfTorsor.projection G j P) ?_
  change (t.left ≫ Limits.pullback.fst P.X.hom j.left) ≫ P.X.hom = j.left
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
  exact (congrArg (· ≫ j.left) (Over.w t)).trans (Category.id_comp j.left)

lemma through_map {I : Fiber G U} {P Q : Fiber G D}
    (f : (reindex G i).obj I ⟶ (reindex G j).obj P) (v : P ⟶ Q)
    (s : Over.mk i.left ⟶ I.X) :
    through i j (f ≫ (reindex G j).map v) s = through i j f s ≫ v.iso.hom := by
  apply Over.OverMorphism.ext
  change ((punctureLift i (I := I) s).left ≫
    f.iso.hom.left ≫ ((reindex G j).map v).iso.hom.left) ≫ FppfTorsor.projection G j Q =
      (((punctureLift i (I := I) s).left ≫ f.iso.hom.left) ≫ FppfTorsor.projection G j P) ≫
        v.iso.hom.left
  simp only [Category.assoc, reindex_map_projection]

/-- A puncture section of the disc torsor underlying a framed modification. -/
def torsorPoint {I : Fiber G U}
    (M : StructuredArrow ((reindex G i).obj I) (reindex G j)) (s : Over.mk i.left ⟶ I.X) :
    Over.mk j.left ⟶ M.right.X := through i j M.hom s

lemma torsorPoint_map {I : Fiber G U}
    {M N : StructuredArrow ((reindex G i).obj I) (reindex G j)} (v : M ⟶ N)
    (s : Over.mk i.left ⟶ I.X) :
    torsorPoint i j M s ≫ v.right.iso.hom = torsorPoint i j N s := by
  unfold torsorPoint
  rw [← through_map, StructuredArrow.w v]

/-- A puncture section of the torsor underlying a framed pair modification. -/
def pairPoint {A : QuotientObject.Fiber G Z U}
    (M : StructuredArrow ((QuotientObject.reindex G Z i).obj A) (QuotientObject.reindex G Z j))
    (s : Over.mk i.left ⟶ A.P.X) : Over.mk j.left ⟶ M.right.P.X :=
  through i j (I := A.P) (P := M.right.P) M.hom.e s

lemma pairPoint_map {A : QuotientObject.Fiber G Z U}
    {M N : StructuredArrow ((QuotientObject.reindex G Z i).obj A) (QuotientObject.reindex G Z j)}
    (v : M ⟶ N) (s : Over.mk i.left ⟶ A.P.X) :
    pairPoint i j M s ≫ v.right.e.iso.hom = pairPoint i j N s := by
  unfold pairPoint
  rw [← through_map]
  have hw : M.hom.e ≫ (reindex G j).map v.right.e = N.hom.e :=
    congrArg (fun w => w.e) (StructuredArrow.w v)
  rw [hw]

/-- The two descriptions of the test object in the base slice. -/
def changeLeg : (Over.map D.hom).obj (Over.mk j.left) ⟶ (Over.map U.hom).obj (Over.mk i.left) :=
  Over.homMk (𝟙 K.left) ((Category.id_comp _).trans ((Over.w i).trans (Over.w j).symm))

lemma directTorsor_point (P : FppfTorsor G) {I : Fiber G U} (g : I ⟶ P.pullback U.hom)
    (s : Over.mk i.left ⟶ I.X) :
    point D.hom P.X _ (torsorPoint i j (directTorsor i j P g) s) =
      changeLeg i j ≫ point U.hom P.X _ (s ≫ g.iso.hom) := by
  apply Over.OverMorphism.ext
  change (((punctureLift i (I := I) s).left ≫ ((reindex G i).map g).iso.hom.left ≫
      (torsorComparison i P).hom.iso.hom.left ≫ (torsorComparison j P).inv.iso.hom.left) ≫
      FppfTorsor.projection G j (P.pullback D.hom)) ≫ Limits.pullback.fst P.X.hom D.hom =
    𝟙 K.left ≫ (s.left ≫ g.iso.hom.left) ≫ Limits.pullback.fst P.X.hom U.hom
  have c : (torsorComparison j P).inv.iso.hom.left ≫ (torsorComparison j P).hom.iso.hom.left =
      𝟙 _ := congrArg (fun v => v.iso.hom.left) (torsorComparison j P).inv_hom_id
  rw [Category.id_comp, Category.assoc, ← torsorComparison_fst, Category.assoc, Category.assoc,
    Category.assoc, ← Category.assoc (torsorComparison j P).inv.iso.hom.left, c,
    Category.id_comp, torsorComparison_fst, reindex_map_projection_assoc,
    punctureLift_fst_assoc, Category.assoc]

lemma directPair_point (P : QuotientObject G Z) {A : QuotientObject.Fiber G Z U}
    (f : A ⟶ (QuotientObject.pullbackFunctor G Z U.hom).obj P) (s : Over.mk i.left ⟶ A.P.X) :
    point D.hom P.P.X _ (pairPoint i j (directPair i j P f) s) =
      changeLeg i j ≫ point U.hom P.P.X _ (s ≫ f.e.iso.hom) := by
  unfold pairPoint
  rw [directPair_hom]
  exact directTorsor_point i j P.P f.e s

/-- A representative formula for a frame on the open gives the same formula
with the disc quotient map and the two puncture sections. -/
theorem point_binary_of_open {P : FppfTorsor H} {Q Y : QuotientObject G Z}
    {I : Fiber H U} {A : QuotientObject.Fiber G Z U}
    (g : I ⟶ P.pullback U.hom) (f : A ⟶ (QuotientObject.pullbackFunctor G Z U.hom).obj Q)
    (a : A ⟶ (QuotientObject.pullbackFunctor G Z U.hom).obj Y)
    (q : P.X ⊗ Q.P.X ⟶ Y.P.X) (s : Over.mk i.left ⟶ I.X) (p : Over.mk i.left ⟶ A.P.X)
    (h : p ≫ a.e.iso.hom = lift (s ≫ g.iso.hom) (p ≫ f.e.iso.hom) ≫ binary U.hom q) :
    pairPoint i j (directPair i j Y a) p =
      lift (torsorPoint i j (directTorsor i j P g) s) (pairPoint i j (directPair i j Q f) p) ≫
        binary D.hom q := by
  apply (point D.hom Y.P.X (Over.mk j.left)).injective
  rw [directPair_point i j Y a p, h, point_binary U.hom q, point_binary D.hom q,
    directPair_point i j Q f p, directTorsor_point i j P g s,
    comp_lift_assoc]

end Langlands.Ngo.Hitchin.DiscFrames
