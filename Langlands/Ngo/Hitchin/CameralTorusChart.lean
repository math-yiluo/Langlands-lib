import Langlands.Ngo.Hitchin.TwistedTorusChart
import Langlands.Ngo.CameralRegularEvaluation

/-! # The regular torus chart from cameral evaluation -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {B : Scheme.{u}} {X : Over B} {k : Type u} [Field k]
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {a : Θ →* R.Aut} {f : X.left ⟶ Spec (.of k)} {A : ToralTwist f ρ a}
  {P : Over X.left} (s : ρ.F.obj (op P))
  {V V' : Over A.base.bundle.left}

attribute [local instance] finite_weylGroup

namespace RegularTorusFrame

/-- Express the toral lift in the outer frame determined by the map to `P`. -/
def cameral (F : RegularTorusFrame A.regular A.cover P V) :
    Cameral.Frame A (.id ρ) (basePoint V) :=
  Cameral.Frame.ofLift (ρ.F.map F.outerPoint.op s) ⟨F.toralPoint, F.toralPoint_base⟩

@[simp] theorem cameral_lift (F : RegularTorusFrame A.regular A.cover P V) :
    (F.cameral s).lift = F.toralPoint := Cameral.Frame.ofLift_lift _ _

theorem cameral_restrict (F : RegularTorusFrame A.regular A.cover P V) (i : V' ⟶ V) :
    (F.restrict i).cameral s =
      (F.cameral s).restrict ((Over.map A.base.bundle.hom).map i) (map_basePoint i) := by
  apply Cameral.Frame.ext_lift
  · change ρ.F.map (((Over.map A.base.bundle.hom).map i) ≫ F.outerPoint).op s = _
    rw [op_comp, ρ.F.map_comp]
    rfl
  · rw [cameral_lift, Cameral.Frame.restrict_lift, cameral_lift]
    rfl

theorem cameral_move (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s)
    (W : A.Weyl) (F : RegularTorusFrame A.regular A.cover P V)
    (q : R.weylGroup ⋊[weylAction a] Θ) :
    (F.move (W.deckSections s hs) W.action (fun _ => W.act_cover) q).cameral s =
      (F.cameral s).move q := by
  apply Cameral.Frame.ext_lift
  · change ρ.F.map (F.outerPoint ≫ ((W.deckSections s hs).deck q.right⁻¹).asIso.hom).op s = _
    rw [op_comp, ρ.F.map_comp, types_comp_apply, W.deckSections_frame, inv_inv, ρ.restrict_act]
    rfl
  · rw [cameral_lift, Cameral.Frame.move_lift _ W, cameral_lift]
    change W.action.act (F.outerPoint ≫ (W.deckSections s hs).coord q.left⁻¹) F.toralPoint = _
    rw [W.deckSections_coord, W.naturality, ConstantFinite.comp_point]
    rfl

theorem regular_preimage (F : RegularTorusFrame A.regular A.cover P V) :
    V.hom ⁻¹ᵁ A.regular = ⊤ := by
  apply top_unique
  intro x _
  exact F.regular ⟨x, rfl⟩

end RegularTorusFrame

variable {J : CommGroupScheme A.base.bundle.left} (e : Cameral.Evaluation A J.toGrp)
  (he : e.Regular)

/-- On every framed regular test the evaluation on the cameral cover is a
multiplicative equivalence with character-valued units. -/
def cameralTorusChart : RegularTorusChart A.regular A.cover P J M where
  ev F := MulEquiv.ofBijective (e.eval (F.cameral s))
    (he.1 _ _ F.regular_preimage (F.cameral s))
  natural := by
    intro V V' iF i g χ
    have w := e.naturality ((Over.map A.base.bundle.hom).map i) (map_basePoint i)
      (iF.cameral s) g χ
    rw [← RegularTorusFrame.cameral_restrict] at w
    exact w

theorem cameralTorusChart_ev (F : RegularTorusFrame A.regular A.cover P V) (g : V ⟶ J.X) :
    (cameralTorusChart s e he).ev F g = e.eval (F.cameral s) g := rfl

/-- The original Weyl and outer translation law is preserved, with the inverse
Weyl action on the lift and right translation on the outer frame. -/
theorem cameralTorusChart_respectsDeck
    (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s)
    (W : A.Weyl) :
    (cameralTorusChart s e he).RespectsDeck a (W.deckSections s hs) W.action
      (fun _ => W.act_cover) := by
  intro V F q g χ
  rw [cameralTorusChart_ev, cameralTorusChart_ev, F.cameral_move s hs W]
  exact e.move (F.cameral s) q g χ

end Langlands.Ngo.Hitchin
