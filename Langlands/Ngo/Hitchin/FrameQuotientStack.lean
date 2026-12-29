import Langlands.Ngo.Hitchin.FrameTransferCoherence
import Langlands.Ngo.Hitchin.FrameQuotientEquivalence
import Langlands.CategoryTheory.Sites.PseudofunctorReindexIso
import Langlands.GroupScheme.TorsorQuotientStackProof

/-! # The Picard stack as the quotient by change of frame -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.CategoryTheory.PseudofunctorHomLift
open Langlands.CategoryTheory.PseudofunctorReindexIso (catStrongTrans)

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

/-- Assemble fibre functors with coherent comparison isomorphisms when the
arrows in the target fibres still have to be lifted one universe. -/
private def toHomLift {B : Type*} [Category* B]
    (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{u+1,u+1}) (G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{u,u+1})
    (A : ∀ T : B, F.obj (.mk (op T)) ⥤ G.obj (.mk (op T)))
    (n : ∀ {S T : B} (f : S ⟶ T),
      (F.map f.op.toLoc).toFunctor ⋙ A S ≅ A T ⋙ (G.map f.op.toLoc).toFunctor)
    (hi : ∀ (T : B) (Q : F.obj (.mk (op T))),
      (n (𝟙 T)).hom.app Q ≫ (G.mapId (.mk (op T))).hom.toNatTrans.app ((A T).obj Q) =
        (A T).map ((F.mapId (.mk (op T))).hom.toNatTrans.app Q))
    (hc : ∀ {R S T : B} (f : S ⟶ T) (g : R ⟶ S) (Q : F.obj (.mk (op T))),
      (n (g ≫ f)).hom.app Q ≫
          (G.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((A T).obj Q) =
        (A R).map ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app Q) ≫
          (n g).hom.app ((F.map f.op.toLoc).toFunctor.obj Q) ≫
            (G.map g.op.toLoc).toFunctor.map ((n f).hom.app Q)) :
    Pseudofunctor.StrongTrans F (homLift.{u+1} G) :=
  catStrongTrans F _ (fun T => A T.unop ⋙
    (ULiftHom.up : G.obj (.mk T) ⥤ ULiftHom.{u+1} (G.obj (.mk T))))
    (fun {_ S} h => NatIso.ofComponents (fun Q =>
      (ULiftHom.up : G.obj (.mk S) ⥤ ULiftHom.{u+1} (G.obj (.mk S))).mapIso ((n h.unop).app Q))
        (fun a => congrArg ULift.up ((n h.unop).hom.naturality a)))
    (fun T Q => congrArg ULift.up (hi T.unop Q))
    (fun {_ _ _} f g Q => congrArg ULift.up (hc f.unop g.unop Q))

section
attribute [local instance] TwistBaseChange.action

set_option maxHeartbeats 1600000 in
private def toQuotient {B : Scheme.{u}} (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
    (G : GroupScheme B) (Z : Over B) [ModObj G.X Z]
    (A : ∀ T : Over B, F.obj (.mk (op T)) ⥤ QuotientObject.Fiber G Z T)
    (n : ∀ {S T : Over B} (f : S ⟶ T),
      (F.map f.op.toLoc).toFunctor ⋙ A S ≅ A T ⋙ QuotientObject.reindex G Z f)
    (hi : ∀ (T : Over B) (Q : F.obj (.mk (op T))),
      (n (𝟙 T)).hom.app Q ≫ (QuotientObject.reindexId G Z T).hom.app ((A T).obj Q) =
        (A T).map ((F.mapId (.mk (op T))).hom.toNatTrans.app Q))
    (hc : ∀ {R S T : Over B} (f : S ⟶ T) (g : R ⟶ S) (Q : F.obj (.mk (op T))),
      (n (g ≫ f)).hom.app Q ≫ (QuotientObject.reindexComp G Z g f).inv.app ((A T).obj Q) =
        (A R).map ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app Q) ≫
          (n g).hom.app ((F.map f.op.toLoc).toFunctor.obj Q) ≫
            (QuotientObject.reindex G Z g).map ((n f).hom.app Q)) :
    Pseudofunctor.StrongTrans F (QuotientObject.quotient G Z) := by
  let d := toHomLift F (QuotientObject.pseudofunctor G Z) A
  dsimp only [QuotientObject.pseudofunctor, LocallyDiscrete.mkPseudofunctor, Cat.of,
    pseudofunctorOfIsLocallyDiscrete, Functor.toCatHom, Cat.Hom.isoMk, NatTrans.toCatHom₂,
    unop_op, Quiver.Hom.unop_op] at d
  exact d (@n) hi (@hc)

end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) [Smooth J.X.hom]

local notation "M" => markedGroup X J p x

/-- The quotient of the represented framed Picard group by changes of frame. -/
abbrev frameQuotientStack : LocallyDiscrete (Over (Spec (.of Ω)))ᵒᵖ ⥤ᵖ Cat.{u+1,u+1} :=
  letI := E.framingAction
  QuotientObject.quotient (M).toGrp E.group.X

set_option maxHeartbeats 1800000 in
/-- Take the torsor of frames together with the class of its tautologically
framed object. The comparison under pullback is `frameTransferIso`. -/
def toFrameQuotientStack : Pseudofunctor.StrongTrans (parameterStack X J p)
    E.frameQuotientStack := by
  let := E.framingAction
  exact toQuotient (markedParameterTests X J p x).F (M).toGrp E.group.X
    E.toFrameQuotient (fun {_ _} f => E.frameTransferIso f)
    (fun _ Q => E.frameTransferIso_id Q)
    (fun {_ _ _} f g Q => E.frameTransferIso_comp f g Q)

variable [IsAffineHom J.X.hom]

theorem frameQuotientStack_isStack :
    E.frameQuotientStack.IsStack (Scheme.fppfTopology.over (Spec (.of Ω))) := by
  let := E.framingAction
  have h : IsAffineHom (centralizer X J p).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom p.left ‹IsAffineHom J.X.hom›
  have : IsAffineHom (M).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) (centralizer X J p).X.hom (mark X x) h
  exact quotientStackStatement (M).toGrp E.group.X

set_option maxHeartbeats 1600000 in
/-- The morphism of stacks is an equivalence on every test scheme. -/
theorem toFrameQuotientStack_isEquivalence (T : Over (Spec (.of Ω))) :
    (E.toFrameQuotientStack.app (.mk (op T))).toFunctor.IsEquivalence := by
  let := E.framingAction
  have := E.toFrameQuotient_isEquivalence T
  change (E.toFrameQuotient T ⋙
    (ULiftHom.equiv : _ ≌ ULiftHom.{u+1} (QuotientObject.Fiber (M).toGrp E.group.X T)).functor).IsEquivalence
  infer_instance

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
