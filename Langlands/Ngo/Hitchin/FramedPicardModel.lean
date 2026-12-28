import Langlands.Ngo.Hitchin.FrameKernelPoints
import Langlands.Ngo.Hitchin.PicardLifts
import Langlands.Ngo.Hitchin.RigidifiedYoneda
import Langlands.GroupScheme.CocycleTorsor
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeBaseChange

/-! # Rigidified representation from the unframed Picard scheme -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

namespace Langlands.Ngo.Hitchin

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J₀ : CommGroupScheme C.left} [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
  {t : Spec (.of Ω) ⟶ Spec (.of k)} {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (he : ∀ T, Function.Injective (markedEvaluation X J₀ p x T))
  (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p))

namespace Framing.FrameKernelQuotient
open PicardLifts FppfTorsor.DescentModel
variable (Q : FrameKernelQuotient X J₀ p x)

local notation "L" => lifts (classProjection x P)
local notation "A" => Over.map P.group.X.hom
local notation "RF" => rigidifiedGroups X J₀ p x

variable {U V : Over P.group.X.left}

private def liftValue (z : (L).obj (op V)) : (RF).obj (op ((A).obj V)) := z.val

private lemma proj (z : (L).obj (op V)) :
    projectionHom x P ((A).obj V) (liftValue P z) = basePoint P.group.X V :=
  congrArg ULift.down z.property

private def translate (z : (L).obj (op V)) (a : (A).obj V ⟶ Q.group.X) :
    (L).obj (op V) := by
  refine ⟨Q.point he a * liftValue P z, ?_⟩
  apply ULift.ext
  change projectionHom x P ((A).obj V) (Q.point he a * liftValue P z) = basePoint P.group.X V
  rw [map_mul, projection_point, one_mul, proj]

private theorem translate_bijective (z : (L).obj (op V)) :
    Function.Bijective (Q.translate he P z) := by
  constructor
  · intro a b h
    have e : Q.point he a * liftValue P z = Q.point he b * liftValue P z :=
      congrArg Subtype.val h
    exact Q.point_injective he (mul_right_cancel e)
  · intro w
    let y := liftValue P w
    let v := liftValue P z
    have hy : projectionHom x P ((A).obj V) (y * v⁻¹) = 1 := by
      rw [map_mul, map_inv, show projectionHom x P _ y = _ from proj P w,
        show projectionHom x P _ v = _ from proj P z, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (Q.exists_point_iff he P _).mpr hy
    exact ⟨a, Subtype.ext (show Q.point he a * v = y by rw [ha, inv_mul_cancel_right])⟩

private def liftInclusion : (L) ⟶ ((A).op ⋙ RF) ⋙ forget CommGrpCat :=
  inclusion (classProjection x P) ≫
    Functor.whiskerLeft (A).op (rigidifiedGroupsForget X J₀ p x).inv

private def value {S : Scheme.{u}} {G : Presheaf S}
    {Y : (Over S)ᵒᵖ ⥤ CommGrpCat.{u+1}} (m : G ⟶ Y ⋙ forget CommGrpCat)
    (V : Over S) (z : G.obj (op V)) : Y.obj (op V) := m.app (op V) z

private def localIso {S : Scheme.{u}} {F G : Presheaf S}
    (i : ∀ {V : Over S}, G.obj (op V) → (F.obj (op V) ≅ G.obj (op V)))
    (h : ∀ {V W : Over S} (f : W ⟶ V) (z : G.obj (op V)) (a : F.obj (op V)),
      G.map f.op ((i z).hom a) = (i (G.map f.op z)).hom (F.map f.op a))
    {U : Over S} (z : G.obj (op U)) :
    (Over.map U.hom).op ⋙ F ≅ (Over.map U.hom).op ⋙ G :=
  NatIso.ofComponents (fun T => i (G.map (basePoint U T.unop).op z)) (by
    intro T W f
    apply ConcreteCategory.hom_ext
    intro a
    let g := (Over.map U.hom).map f.unop
    change (i (G.map (basePoint U W.unop).op z)).hom (F.map g.op a) =
      G.map g.op ((i (G.map (basePoint U T.unop).op z)).hom a)
    rw [h, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun b => (i (G.map b.op z)).hom (F.map g.op a))
      (basePoint_natural f.unop).symm)

private def translationIso {S : Scheme.{u}} (F G : Presheaf S)
    (Y : (Over S)ᵒᵖ ⥤ CommGrpCat.{u+1})
    (b : ∀ V, F.obj (op V) → Y.obj (op V))
    (m : G ⟶ Y ⋙ forget CommGrpCat)
    (t : ∀ V, G.obj (op V) → F.obj (op V) → G.obj (op V))
    (hb : ∀ {V W} (f : W ⟶ V) a, Y.map f.op (b V a) = b W (F.map f.op a))
    (ht : ∀ V z a, value m V (t V z a) = b V a * value m V z)
    (hi : ∀ V, Function.Injective (value m V))
    (hj : ∀ V z, Function.Bijective (t V z))
    {U : Over S} (z : G.obj (op U)) :
    (Over.map U.hom).op ⋙ F ≅ (Over.map U.hom).op ⋙ G :=
  localIso (F := F) (G := G) (fun {V} w => (Equiv.ofBijective _ (hj V w)).toIso) (by
    intro V W f w a
    change G.map f.op (t V w a) = t W (G.map f.op w) (F.map f.op a)
    apply hi W
    have hm (y : G.obj (op V)) : value m W (G.map f.op y) = Y.map f.op (value m V y) :=
      types_congr_hom (m.naturality f.op) y
    rw [hm, ht, map_mul, hb, ht, hm]) z

private lemma translate_ulift (z : (L).obj (op V)) :
    Function.Bijective (fun a : ((A).op ⋙ (schemeYoneda _).obj Q.group.X).obj (op V) =>
      Q.translate he P z a.down) :=
  (Q.translate_bijective he P z).comp Equiv.ulift.bijective

set_option maxHeartbeats 950000 in
/-- Translation by one lift identifies all lifts over its base with the kernel. -/
def liftIso (z : (L).obj (op U)) :
    (Over.map U.hom).op ⋙ ((A).op ⋙ (schemeYoneda _).obj Q.group.X) ≅
      (Over.map U.hom).op ⋙ (L) :=
  translationIso ((A).op ⋙ (schemeYoneda _).obj Q.group.X) (L) ((A).op ⋙ RF)
    (fun _ a => Q.point he a.down) (liftInclusion (x := x) P)
    (fun V w a => Q.translate he P (V := V) w a.down)
    (fun f a => Q.point_natural he ((A).map f) a.down)
    (fun _ _ _ => rfl)
    (fun _ _ _ h => Subtype.ext h)
    (fun V => Q.translate_ulift he P (V := V)) (U := U) z

include Q he in
private lemma model (z : (L).obj (op U)) :
    ∃ N : Model ((Over.map U.hom).op ⋙ (L)), Smooth N.X.hom := by
  let H := (Over.pullback P.group.X.hom).obj Q.group.X
  let D := (Over.pullback U.hom).obj H
  let i : (schemeYoneda U.left).obj D ≅ (Over.map U.hom).op ⋙ (L) :=
    schemeYonedaBaseChangeIso U.hom H ≪≫
      Functor.isoWhiskerLeft (Over.map U.hom).op (schemeYonedaBaseChangeIso P.group.X.hom Q.group.X) ≪≫
      Q.liftIso he P z
  have ha : IsAffineHom H.hom := MorphismProperty.pullback_snd _ _ Q.affine
  have hs : Smooth H.hom := MorphismProperty.pullback_snd _ _ Q.smooth
  have hu : Surjective H.hom :=
    MorphismProperty.pullback_snd _ _ (CocycleTorsor.surjective_groupScheme_hom Q.group)
  have hd : Smooth D.hom := MorphismProperty.pullback_snd _ _ hs
  exact ⟨⟨D, i, MorphismProperty.pullback_snd _ _ ha, inferInstance,
    inferInstance, MorphismProperty.pullback_snd _ _ hu⟩, hd⟩

include Q he P in
theorem rigidified_nonempty : Nonempty (RigidifiedRepresentation X J₀ p x) := by
  obtain ⟨Z, hs, ⟨r⟩⟩ := smooth_representation P.smooth (rigidifiedClasses_isSheaf X J₀ p x he)
    (classProjection_locallySurjective x P) (fun b z => Q.model he P (U := Over.mk b) z)
  exact ⟨RigidifiedRepresentation.ofScheme X J₀ p x Z
    ((Functor.RepresentableBy.equivUliftYonedaIso.{u+1} _ _) r).symm hs he⟩

end Framing.FrameKernelQuotient

include P he in
/-- A finite étale bound on sections and injective evaluation suffice to pass
from an unframed Picard representation to a framed one over an algebraically closed field. -/
theorem rigidified_of_unframed [IsAlgClosed Ω]
    (h : SectionsEmbedInFiniteEtale (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p)) :
    Nonempty (RigidifiedRepresentation X J₀ p x) := by
  obtain ⟨Q⟩ := Framing.frameKernelQuotient_nonempty X J₀ p x h he
  exact Q.rigidified_nonempty he P

end Langlands.Ngo.Hitchin
