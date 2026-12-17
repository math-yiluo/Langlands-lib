import Langlands.Ngo.Endoscopy.TwistedTransfer
import Langlands.Ngo.ToralTransferProof
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.EtaleTwistMapProof

/-! Descent of the finite morphism of invariant quotients. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard

universe u v w

private lemma map_square {C C' : Type*} [Category* C] [Category* C']
    (F : Cᵒᵖ ⥤ C') {A B : C} (i : A ⟶ B) (a : A ⟶ A) (b : B ⟶ B)
    (h : i ≫ b = a ≫ i) : F.map b.op ≫ F.map i.op = F.map i.op ≫ F.map a.op := by
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, h]

/-- Equivariance of the inclusion of invariant rings for a common lattice action. -/
theorem toralTransfer_transport (R : Type u) [CommRing R] {I J : Type v}
    {X : Type u} [AddCommGroup X] {Y : Type w} [AddCommGroup Y]
    {P : RootDatum I X Y} {H : RootDatum J X Y}
    (h : toralInvariants R P ≤ toralInvariants R H)
    (a : H.Aut) (b : P.Aut) (hab : a.weightEquiv = b.weightEquiv) :
    (toralBaseTransport R H a).asIso.hom ≫ toralTransfer R P H h =
      toralTransfer R P H h ≫ (toralBaseTransport R P b).asIso.hom := by
  have he : toralTransport R H a⁻¹ = toralTransport R P b⁻¹ := by
    apply congrArg (fun e : X ≃ₗ[ℤ] X => toralMap R e.toLinearMap)
    rw [RootPairing.Equiv.weightEquiv_inv, RootPairing.Equiv.weightEquiv_inv, hab]
  have hm : CommAlgCat.ofHom (Subalgebra.inclusion h) ≫
      CommAlgCat.ofHom (invariantTransport R H a⁻¹) =
      CommAlgCat.ofHom (invariantTransport R P b⁻¹) ≫
        CommAlgCat.ofHom (Subalgebra.inclusion h) := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun g => g x.val) he
  exact map_square (algSpec (CommRingCat.of R)) _ _ _ hm

namespace TorsorDatum

variable {S : Scheme.{u}} {D : BasedDatum.{v,u,w}}
    {G : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)}
    (d : TorsorDatum D G) (R : Type u) [CommRing R]

/-- The Weyl correction to the ambient based action vanishes on its quotient. -/
theorem transfer_equivariant (p : KappaPi0 D d.κ d.b) :
    (toralBaseTransport R d.H.datum (kappaOH D d.κ d.b p).val).asIso.hom ≫
        toralTransfer R D.datum d.H.datum (d.transferInclusion R) =
      toralTransfer R D.datum d.H.datum (d.transferInclusion R) ≫
        (toralBaseTransport R D.datum (kappaOG D d.κ d.b p).val).asIso.hom := by
  let g := kappaTheta D d.κ d.b p
  have h : (toralBaseTransport R D.datum (extendedAut D g)).asIso.hom =
      (toralBaseTransport R D.datum (kappaOG D d.κ d.b p).val).asIso.hom := by
    rw [extendedAut_apply, map_mul]
    change (toralBaseTransport R D.datum g.right.val).asIso.hom ≫
      (toralBaseTransport R D.datum g.left.val).asIso.hom = _
    rw [toralBaseTransport_weyl, Category.comp_id]
    rfl
  exact (toralTransfer_transport R (d.transferInclusion R) (kappaOH D d.κ d.b p).val
    (extendedAut D g) (kappaOH_weight D d.κ d.b p)).trans (congrArg (_ ≫ ·) h)

end TorsorDatum

set_option backward.isDefEq.respectTransparency.types false in
/-- The finite endoscopic morphism on the two twisted bases of §1.9. -/
theorem twistedTransfer : TwistedTransferStatement.{u,v,w} := by
  intro S D G d E R _ _ f A B
  let p := toralTransfer R D.datum d.H.datum (d.transferInclusion R)
  constructor
  · apply twistMap (B.base.restrict E.overH) (A.base.restrict d.overG) ((Over.pullback f).map p)
    intro g
    exact ((Over.pullback f).map_comp _ _).symm.trans
      ((congrArg (Over.pullback f).map (d.transfer_equivariant R g)).trans
        ((Over.pullback f).map_comp _ _))
  · intro ν hν
    have : Finite D.datum.weylGroup := finite_weylGroup D.datum
    obtain ⟨_, _, hfin, _⟩ := toralTransferFinite R D.X D.Y D.I d.H.I
      D.datum d.H.datum (kappaRootSubdatum D d.κ)
    exact TwistedSpace.IsTwistOf.property (p := p) (f := f) (B := B.base.restrict E.overH)
      (C := A.base.restrict d.overG) (q := ν) @IsFinite hν hfin

end Langlands.Ngo
