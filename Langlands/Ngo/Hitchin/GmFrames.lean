import Langlands.AlgebraicGeometry.Picard.AutomorphismPresheaf
import Langlands.AlgebraicGeometry.Picard.GroupoidClasses
import Langlands.GroupScheme.TorsorChangeGroup
import Langlands.GroupScheme.TorsorProduct

/-! # Multiplicative torsors and the line bundles of a spectral curve -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

/-- Torsors for the multiplicative group on a scheme. -/
abbrev GmTorsor (Y : Scheme.{u}) := FppfTorsor (Gm Y).toGrp

/-- Pull back a torsor and identify the group with the multiplicative group
on the source by the equivalence on units. -/
def GmTorsor.pull {Y Z : Scheme.{u}} (f : Z ⟶ Y) : GmTorsor Y ⥤ GmTorsor Z :=
  FppfTorsor.pullbackFunctor (Gm Y).toGrp f ⋙ FppfTorsor.changeGroupFunctor (Gm.baseChangeIso f)

/-- The line bundle of a torsor, as a class in the ordinary Picard group. -/
def torsorLineClass {Y : Scheme.{u}} (e : PicardGroupoid Y ≌ GmTorsor Y) (P : GmTorsor Y) :
    Langlands.AlgebraicGeometry.Picard.Group Y := (e.inverse.obj P).of.classOf

/-- An equivalence by the torsor of frames, natural for pullbacks and
compatible on classes with balanced products. -/
structure GmFrameEquivalence where
  equiv : ∀ Y : Scheme.{u}, PicardGroupoid Y ≌ GmTorsor Y
  frame : ∀ {Y : Scheme.{u}} (L : PicardGroupoid Y) (T : Over Y),
    (T ⟶ ((equiv Y).functor.obj L).X) ≃
      ((PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial Y)) ⟶
        (PicardGroupoid.pullback T.hom).obj L)
  restrict : ∀ {Y : Scheme.{u}} (L : PicardGroupoid Y) {T U : Over Y}
    (i : U ⟶ T) (p : T ⟶ ((equiv Y).functor.obj L).X),
    frame L U (i ≫ p) = (PicardGroupoid.pseudofunctor.presheafHom
      (Core.mk (LineBundle.trivial Y)) L).map i.op (frame L T p)
  scalar : ∀ {Y : Scheme.{u}} (L : PicardGroupoid Y) (T : Over Y)
    (g : T ⟶ (Gm Y).X) (p : T ⟶ ((equiv Y).functor.obj L).X),
    frame L T (g • p) = PicardGroupoid.unitHomEquiv
      ((LineBundle.pullback T.hom).obj (LineBundle.trivial Y)) (Gm.pointsEquiv Y T g) ≫ frame L T p
  map : ∀ {Y : Scheme.{u}} {L M : PicardGroupoid Y} (v : L ⟶ M) (T : Over Y)
    (p : T ⟶ ((equiv Y).functor.obj L).X),
    frame M T (p ≫ ((equiv Y).functor.map v).iso.hom) =
      frame L T p ≫ (PicardGroupoid.pullback T.hom).map v
  pullIso : ∀ {Y Z : Scheme.{u}} (f : Z ⟶ Y),
    PicardGroupoid.pullback f ⋙ (equiv Z).functor ≅ (equiv Y).functor ⋙ GmTorsor.pull f
  product : ∀ {Y : Scheme.{u}} {P Q : GmTorsor Y} (D : FppfTorsor.ContractedProduct P Q),
    torsorLineClass (equiv Y) D.Q = torsorLineClass (equiv Y) P + torsorLineClass (equiv Y) Q

/-- The frame comparison used for the Picard group of the spectral curve. -/
def GmFrameStatement : Prop := Nonempty GmFrameEquivalence.{u}

namespace GmFrameEquivalence

variable (E : GmFrameEquivalence.{u}) {Y Z : Scheme.{u}}

/-- The Picard class attached to a multiplicative torsor. -/
abbrev toClass (P : GmTorsor Y) := torsorLineClass (E.equiv Y) P

theorem toClass_eq_iff (P Q : GmTorsor Y) : E.toClass P = E.toClass Q ↔ Nonempty (P ≅ Q) := by
  rw [toClass, toClass, torsorLineClass, torsorLineClass, LineBundle.classOf_eq_iff_iso]
  constructor
  · rintro ⟨e⟩
    exact ⟨asIso ((E.equiv Y).inverse.preimage ⟨e⟩)⟩
  · rintro ⟨e⟩
    exact ⟨((E.equiv Y).inverse.map e.hom).iso⟩

theorem toClass_frame (L : PicardGroupoid Y) :
    E.toClass ((E.equiv Y).functor.obj L) = L.of.classOf :=
  (LineBundle.classOf_eq_iff_iso _ _).mpr ⟨((E.equiv Y).unitIso.inv.app L).iso⟩

theorem toClass_surjective (Y : Scheme.{u}) : Function.Surjective (E.toClass (Y := Y)) := by
  intro c
  let L := Langlands.AlgebraicGeometry.Picard.Group.lineBundleRepresentative Y c
  exact ⟨(E.equiv Y).functor.obj (Core.mk L), (E.toClass_frame _).trans
    (Langlands.AlgebraicGeometry.Picard.Group.classOf_lineBundleRepresentative Y c)⟩

theorem toClass_pull (f : Z ⟶ Y) (P : GmTorsor Y) :
    E.toClass ((GmTorsor.pull f).obj P) =
      Langlands.AlgebraicGeometry.Picard.Group.pullback f (E.toClass P) := by
  let L := (E.equiv Y).inverse.obj P
  let e := (E.pullIso f).app L ≪≫ (GmTorsor.pull f).mapIso ((E.equiv Y).counitIso.app P)
  exact ((E.toClass_eq_iff _ _).mpr ⟨e.symm⟩).trans ((E.toClass_frame _).trans
    (Langlands.AlgebraicGeometry.Picard.Group.pullback_lineBundle_classOf f L.of).symm)

end GmFrameEquivalence

end Langlands.Ngo.Hitchin
