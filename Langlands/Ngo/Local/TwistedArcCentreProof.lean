import Langlands.Ngo.KostantSectionProjection
import Langlands.Ngo.Local.TwistedArcCentre
import Langlands.GroupScheme.IdentityComponentRationalTransport

/-! # Central representatives on a twisted arc -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w
open Langlands.GroupScheme.IdentityComponent
open scoped HenselianComponents

namespace Langlands.Ngo.Local

section Reduction

variable {R : Type u} [CommRing R]
  {H J : GroupScheme (Spec (.of R))}
  [Smooth H.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]

/-- Reducing a transported section gives the image of its component under
  the induced isomorphism of rational component groups. -/
theorem reductionComponent_transport (F : Type u) [Field F] [Algebra R F]
    (i : H ≅ J) (z : rationalPoints H) :
    reductionComponent F J (z ≫ i.hom.hom.hom) =
      rationalComponentEquiv ((baseChange (Spec.algebraMap R F)).mapIso i)
        (reductionComponent F H z) := by
  exact congrArg (rationalComponentProjection ((baseChange (Spec.algebraMap R F)).obj J))
    (baseChangeSectionHom_naturality (Spec.algebraMap R F) i.hom z)

private theorem transfer_sections {F : Type u} [Field F] [Algebra R F]
    (i : H ≅ J) {L : Type*} (sec : L → rationalPoints H)
    (hs : Function.Surjective (reductionComponent F H ∘ sec)) :
    Function.Surjective (reductionComponent F J ∘ fun ψ => sec ψ ≫ i.hom.hom.hom) := by
  let b := Spec.algebraMap R F
  let e := rationalComponentEquiv ((baseChange b).mapIso i)
  intro y
  obtain ⟨ψ, hψ⟩ := hs (e.symm y)
  refine ⟨ψ, Eq.trans ?_ ((congrArg e hψ).trans (e.apply_symm_apply y))⟩
  exact reductionComponent_transport F i (sec ψ)

end Reduction

private theorem pullback_properties {X : Scheme.{u}} {H J : GroupScheme X}
    [Smooth J.X.hom] [IsAffineHom J.X.hom] (i : H ≅ J) : Smooth H.X.hom ∧ IsAffineHom H.X.hom := by
  have : IsIso i.hom.hom.hom := (Grp.forget _).map_isIso i.hom
  have : IsIso i.hom.hom.hom.left := (Over.forget _).map_isIso i.hom.hom.hom
  rw [← Over.w i.hom.hom.hom]
  exact ⟨inferInstance, inferInstance⟩

set_option maxHeartbeats 1200000 in
/-- Transfer the split central representatives and their component surjectivity
through the chosen outer frame. -/
theorem twistedArcCentre : TwistedArcCentreStatement.{u,v,w} := by
  intro h k _ G _ p χ ε L e S f D _ ρ a A β B V W U K hg R F _ _ _ _ _ q s c l hl hr
  obtain ⟨x, rfl⟩ := (A.splitBaseFrame p e s).surjective c
  intro J hsm haf
  let H := (baseChange x.left).obj (regularCentralizer (adjointAction G) ε)
  let i : H ≅ J := K.sectionGroupIso s x
  obtain ⟨hs, ha⟩ := pullback_properties i
  obtain ⟨sec, hsec, ht⟩ := h p hg (adjointAction G) (vectorActions G).adjoint_spec χ
    K.isCharacteristic ε K.isKostant L e x.left l ((Over.w x).trans hl) hr
  refine ⟨fun ψ => sec ψ ≫ i.hom.hom.hom, transfer_sections i sec hsec, ?_⟩
  intro ψ
  obtain ⟨t, hc, he, hm⟩ := ht ψ
  exact ⟨t, hc, (K.sectionGroupIso_projection s x (sec ψ)).trans he, hm⟩

end Langlands.Ngo.Local
