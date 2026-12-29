import Langlands.Ngo.Hitchin.FrameTransferTorsor

/-! # Coherent restriction of the quotient by frames -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

section

attribute [local instance] TwistBaseChange.action
variable {B : Scheme.{u}} (G : GroupScheme B) (U : Over B) [ModObj G.X U]
  {R S T : Over B}

local notation "F" => QuotientObject.Fiber G U
local notation "r" => QuotientObject.reindex G U
local notation "pr" => FppfTorsor.projection G

private theorem natural_of_projection (f : S ⟶ T) {A A' : F T} {C C' : F S}
    (j : A ⟶ A') (k : C ⟶ C') (i : C ⟶ ((r) f).obj A) (l : C' ⟶ ((r) f).obj A')
    (h : k.e.iso.hom.left ≫ l.e.iso.hom.left ≫ pr f A'.P =
      (i.e.iso.hom.left ≫ pr f A.P) ≫ j.e.iso.hom.left) :
    k ≫ l = i ≫ ((r) f).map j := by
  apply QuotientObject.Hom.ext
  apply hom_ext_projection G f (P := A'.P)
  change (k.e.iso.hom.left ≫ l.e.iso.hom.left) ≫ pr f A'.P =
    (i.e.iso.hom.left ≫ ((reindex G f).map j.e).iso.hom.left) ≫ pr f A'.P
  rw [Category.assoc, h, Category.assoc, Category.assoc, reindex_map_projection]

private theorem id_of_projection {A C : F T} (k : C ⟶ A) (i : C ⟶ ((r) (𝟙 T)).obj A)
    (h : i.e.iso.hom.left ≫ pr (𝟙 T) A.P = k.e.iso.hom.left) :
    i ≫ (QuotientObject.reindexId G U T).hom.app A = k := by
  apply QuotientObject.Hom.ext
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  change i.e.iso.hom.left ≫ (reindexIdHom G T A.P).iso.hom.left = k.e.iso.hom.left
  rwa [reindexIdHom_left]

private theorem comp_of_projection (f : S ⟶ T) (g : R ⟶ S)
    {A : F T} {C : F S} {L L' : F R}
    (k : L ⟶ L') (i : C ⟶ ((r) f).obj A) (j : L' ⟶ ((r) g).obj C)
    (l : L ⟶ ((r) (g ≫ f)).obj A)
    (h : l.e.iso.hom.left ≫ pr (g ≫ f) A.P =
      k.e.iso.hom.left ≫ (j.e.iso.hom.left ≫ pr g C.P) ≫ i.e.iso.hom.left ≫ pr f A.P) :
    l ≫ (QuotientObject.reindexComp G U g f).inv.app A = k ≫ j ≫ ((r) g).map i := by
  rw [← cancel_mono ((QuotientObject.reindexComp G U g f).hom.app A),
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  apply QuotientObject.Hom.ext
  apply hom_ext_projection G (g ≫ f) (P := A.P)
  change l.e.iso.hom.left ≫ pr (g ≫ f) A.P =
    ((k.e.iso.hom.left ≫ j.e.iso.hom.left ≫ ((reindex G g).map i.e).iso.hom.left) ≫
      (reindexCompHom G g f A.P).iso.hom.left) ≫ pr (g ≫ f) A.P
  rw [Category.assoc, reindexComp_projection, Category.assoc, Category.assoc,
    h, Category.assoc]
  exact congrArg (fun v => k.e.iso.hom.left ≫ j.e.iso.hom.left ≫ v)
    (reindex_map_projection_assoc G g (Q := (reindex G f).obj A.P) i.e (pr f A.P)).symm

end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) [Smooth J.X.hom]
  {R S T : Over (Spec (.of Ω))}

local notation "D" => markedParameterTests X J p x
local notation "M" => markedGroup X J p x

/-- The frame quotient functor commutes with pullback up to natural isomorphism. -/
def frameTransferIso (f : S ⟶ T) :
    letI := E.framingAction
    ((D).F.map f.op.toLoc).toFunctor ⋙ E.toFrameQuotient S ≅
      E.toFrameQuotient T ⋙ QuotientObject.reindex (M).toGrp E.group.X f := by
  let := E.framingAction
  let := TwistBaseChange.action S.hom (M).toGrp E.group.X
  let := TwistBaseChange.action T.hom (M).toGrp E.group.X
  refine NatIso.ofComponents (fun Q => (Groupoid.isoEquivHom _ _).symm
    (E.frameTransferQuotient Q f)) ?_
  intro Q Q' a
  refine natural_of_projection (M).toGrp E.group.X f ((E.toFrameQuotient T).map a)
    ((E.toFrameQuotient S).map (((D).F.map f.op.toLoc).toFunctor.map a))
    (E.frameTransferQuotient Q f) (E.frameTransferQuotient Q' f) ?_
  exact (congrArg ((E.mapFrameSpace (((D).F.map f.op.toLoc).toFunctor.map a)).left ≫ ·)
    (E.frameTransferTorsor_projection Q' f)).trans ((E.frameTransfer_natural f a).trans
      (congrArg (· ≫ (E.mapFrameSpace a).left) (E.frameTransferTorsor_projection Q f).symm))

theorem frameTransferIso_id (Q : (D).Under T) :
    letI := E.framingAction
    (E.frameTransferIso (𝟙 T)).hom.app Q ≫
      (QuotientObject.reindexId (M).toGrp E.group.X T).hom.app ((E.toFrameQuotient T).obj Q) =
    (E.toFrameQuotient T).map (((D).F.mapId (.mk (op T))).hom.toNatTrans.app Q) := by
  let := E.framingAction
  let := TwistBaseChange.action T.hom (M).toGrp E.group.X
  exact id_of_projection (M).toGrp E.group.X
    ((E.toFrameQuotient T).map (((D).F.mapId (.mk (op T))).hom.toNatTrans.app Q))
    (E.frameTransferQuotient Q (𝟙 T)) ((E.frameTransferTorsor_projection Q (𝟙 T)).trans
      (E.frameTransfer_id Q))

theorem frameTransferIso_comp (f : S ⟶ T) (g : R ⟶ S) (Q : (D).Under T) :
    letI := E.framingAction
    (E.frameTransferIso (g ≫ f)).hom.app Q ≫
      (QuotientObject.reindexComp (M).toGrp E.group.X g f).inv.app ((E.toFrameQuotient T).obj Q) =
    (E.toFrameQuotient R).map (frameCompIso (D).F Q f g).hom ≫
      (E.frameTransferIso g).hom.app ((D).pull f Q) ≫
        (QuotientObject.reindex (M).toGrp E.group.X g).map ((E.frameTransferIso f).hom.app Q) := by
  let := E.framingAction
  let := TwistBaseChange.action S.hom (M).toGrp E.group.X
  let := TwistBaseChange.action T.hom (M).toGrp E.group.X
  let := TwistBaseChange.action R.hom (M).toGrp E.group.X
  refine comp_of_projection (M).toGrp E.group.X f g
    ((E.toFrameQuotient R).map (frameCompIso (D).F Q f g).hom)
    (E.frameTransferQuotient Q f) (E.frameTransferQuotient ((D).pull f Q) g)
    (E.frameTransferQuotient Q (g ≫ f)) ?_
  refine (E.frameTransferTorsor_projection Q (g ≫ f)).trans ((E.frameTransfer_comp Q f g).trans ?_)
  exact congrArg ((E.mapFrameSpace (frameCompIso (D).F Q f g).hom).left ≫ ·)
    (congrArg₂ (· ≫ ·) (E.frameTransferTorsor_projection ((D).pull f Q) g).symm
      (E.frameTransferTorsor_projection Q f).symm)

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
