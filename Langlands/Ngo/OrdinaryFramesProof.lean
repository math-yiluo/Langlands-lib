import Langlands.Ngo.OrdinaryFrames
import Langlands.Ngo.PointedOrbitProof
import Langlands.Ngo.PointedTranslation

/-! # The orbit of transferred frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open ToralTwist Nonstandard Nonstandard.ReductiveLieOrbit Cameral
universe u v i y

attribute [local instance] finite_weylGroup

section
variable {k : Type u} [Field k] {I : Type i} [Finite I] {X : Type u} {Y : Type y}
  [AddCommGroup X] [AddCommGroup Y] {R : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (.of k)}
  {D E : Type v} [Group D] [Group E] {ρ : EtaleRightTorsor S D} {Q : EtaleRightTorsor S E}
  {a : D →* R.Aut} {θ : E →* D} {A : ToralTwist f ρ a} {W : A.Weyl}
  {δ : Q.ChangeOfGroup ρ θ}

private theorem frame_exists [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] [R.IsReduced] (b : R.Base) (hk : GoodCharacteristic k b)
    {B : Scheme.{u}} {r : B ⟶ S} (c : Over.mk r ⟶ A.base.bundle)
    (hc : c.left ⁻¹ᵁ A.regular = ⊤) (hW : W.SimplyTransitive)
    {K : Type u} [Field K] [IsSepClosed K] (x : Spec (.of K) ⟶ B) :
    Nonempty (Frame A δ (parameter c (Over.mk x))) := by
  let τ := pairTorsor W c hW hc (locally_frame_lift b hk c hc)
  obtain ⟨z⟩ := PointedOrbit.nonempty_frame τ x
  obtain ⟨s⟩ := PointedOrbit.nonempty_frame Q (x ≫ r)
  let t := Frame.ofLift (δ.map.app _ s) (pairLift (c := c) z)
  exact ⟨⟨s, t.x, t.covers⟩⟩

open ConstantFinite in
private theorem frames_related {T : Over S} [Nonempty T.left] [Subsingleton T.left]
    {c : T ⟶ A.base.bundle} (hW : W.SimplyTransitive) (hc : c.left ⁻¹ᵁ A.regular = ⊤)
    (p p' : Frame A δ c) : ∃ q, p.move q = p' := by
  obtain ⟨d, hd, -⟩ := Q.existsUnique_const p.s p'.s
  let w := Weyl.division hW hc p.toLift p'.toLift
  let v := labels ((W.chart p.outer.s).symm w)
  obtain ⟨t⟩ := ‹Nonempty T.left›
  have hv : LocallyConstant.const T.left (v t) = v := by
    apply LocallyConstant.ext
    intro z
    exact congrArg v (Subsingleton.elim t z)
  refine ⟨⟨(v t)⁻¹, d⟩, Frame.ext_lift hd ?_⟩
  rw [Frame.move_lift p W]
  change W.action.act (W.chart p.outer.s (point T ((v t)⁻¹)⁻¹)) p.lift = p'.lift
  rw [inv_inv, ← sectionOf_const, hv]
  unfold v
  rw [sectionOf_labels, MulEquiv.apply_symm_apply]
  exact Weyl.division_act hW hc p.toLift p'.toLift

end

attribute [local instance] OrdinaryPair.field OrdinaryPair.valuation OrdinaryPair.baseField
  OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra fieldL algebraL closedL

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})

private theorem endoscopic_transitive : P.V.SimplyTransitive :=
  toralTwistTorsor P.k P.d.H.datum P.d.b (P.d.positive.goodCharacteristic P.good) _ _ _ P.B P.V

private theorem lift_nonempty : Nonempty P.Lift :=
  frame_exists P.d.b (P.d.positive.goodCharacteristic P.good) P.c (P.framed.regular P.reg)
    (endoscopic_transitive P) (algebraBaseMap P.F P.s.L)

private theorem transferred_move (p p' : P.Lift) :
    ∃ q ∈ kappaStabilizer P.D P.d.κ,
      (P.ambientFrame p).outer.move q = (P.ambientFrame p').outer := by
  have hc := P.framed.regular P.reg
  let T := (Over.map (Spec.algebraMap ↥𝒪[P.F] P.F)).obj (Over.mk (algebraBaseMap P.F P.s.L))
  have : Nonempty T.left := inferInstanceAs (Nonempty (Spec (.of P.s.L)))
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (Spec (.of P.s.L)))
  obtain ⟨q, hq⟩ := frames_related (endoscopic_transitive P) (P.B.regular_comp hc _) p p'
  let z : EndoscopicExtension P.D P.d.κ P.d.b (MonoidHom.id _) := ⟨q.left, q.right⟩
  let g := kappaTransfer P.D P.d.κ P.d.b (MonoidHom.id _) z
  let t := kappaTheta P.D P.d.κ P.d.b z.right
  let u := kappaWeyl P.D P.d.κ z.left
  have ht : t ∈ kappaStabilizer P.D P.d.κ := z.right.val.property
  have hmem := (kappaStabilizer P.D P.d.κ).mul_mem (kappaWeyl_fixed P.D P.d.κ z.left) ht
  refine ⟨SemidirectProduct.inl u * t, hmem, ?_⟩
  have he : SemidirectProduct.inl u * t = (⟨g.left, t.right⟩ : ExtendedWeyl P.D) := by
    ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right] <;> rfl
  rw [he, ← hq]
  unfold ambientFrame
  rw [Frame.transfer_move P.framed p _ q ⟨g.left, g.right⟩ rfl
    (kappaTransfer_lattices P.D P.d.κ P.d.b (MonoidHom.id _) z).1.symm, Frame.outer_move]
  rfl

end OrdinaryPair

/-- Change the endoscopic frame using simple transitivity, then transfer
its label through the component group lift in the Weyl extension. -/
theorem ordinaryFrames : OrdinaryFramesStatement.{u,i,y} := by
  intro P
  refine ⟨P.lift_nonempty, P.transferred_move, ?_⟩
  intro p σ m g a
  let c := parameter P.c (Over.mk (algebraBaseMap P.F P.s.L))
  have hc : g ≫ c = c := by
    unfold c parameter
    rw [← Category.assoc]
    exact congrArg (· ≫ P.c) (Over.OverMorphism.ext (Over.w m))
  let p' : P.Lift := p.restrict g hc
  obtain ⟨q, hq, h⟩ := P.transferred_move p p'
  refine ⟨q, hq, ?_, ?_⟩
  · have e := congrArg Frame.s h.symm
    change P.d.overG.map.app _ (P.d.P.F.map g.op p.s) = _ at e
    rw [NatTrans.naturality_apply] at e
    exact e
  · have e := congrArg Frame.lift h.symm
    rw [Frame.move_lift _ P.W] at e
    have hh : g ≫ a.lift = (P.ambientFrame p').lift := by
      change g ≫ (P.A.space.chart (P.d.overG.map.app _ p.s) p.x) =
        P.A.space.chart (P.d.overG.map.app _ (P.d.P.F.map g.op p.s)) (g ≫ p.x)
      rw [NatTrans.naturality_apply, P.A.space.naturality]
    exact hh.trans e

end Langlands.Ngo
