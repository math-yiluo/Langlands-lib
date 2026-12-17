import Langlands.Ngo.Hitchin.LineTwistAction
import Langlands.Ngo.Hitchin.ToralLineTwist
import Langlands.Ngo.ToralTwistWeyl
import Langlands.AlgebraicGeometry.AffinePointGluing

/-! # The Weyl action on the twisted toral bundle -/

noncomputable section
universe u v w z

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.AffinePoints Langlands.Ngo.Hitchin
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

variable {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} [Finite I]

namespace ToralDilation

private lemma scalar_transport_affine (δ : ToralDilation R P) (d : P.Aut)
    (B : Type u) [CommRing B] [Algebra R B]
    (t : (algSpec (.of R)).obj (op (CommAlgCat.of R B)) ⟶ (Gm (Spec (.of R))).X)
    (x : (algSpec (.of R)).obj (op (CommAlgCat.of R B)) ⟶ toralSpace R X) :
    δ.spaceAction.act t x ≫ (toralSpaceTransport R P d).asIso.hom =
      δ.spaceAction.act t (x ≫ (toralSpaceTransport R P d).asIso.hom) := by
  have he (y : toralAlgebra R X →ₐ[R] B) :
      (algSpec (.of R)).map (CommAlgCat.ofHom y).op ≫ (toralSpaceTransport R P d).asIso.hom =
        (algSpec (.of R)).map (CommAlgCat.ofHom (y.comp (toralTransport R P d⁻¹))).op :=
    ((algSpec (.of R)).map_comp (CommAlgCat.ofHom y).op
      (CommAlgCat.ofHom (toralTransport R P d⁻¹)).op).symm
  obtain ⟨b, rfl⟩ := (Gm.affinePointsEquiv (R := CommRingCat.of B)
    ((algSpec (.of R)).obj (op (CommAlgCat.of R B))).hom).symm.surjective t
  obtain ⟨y, rfl⟩ : ∃ y : toralAlgebra R X →ₐ[R] B,
      (algSpec (.of R)).map (CommAlgCat.ofHom y).op = x :=
    ⟨(algSpec.fullyFaithful.preimage x).unop.hom, algSpec.fullyFaithful.map_preimage x⟩
  let F := algSpec (.of R)
  have hy := congrArg (fun k => k ≫ (toralSpaceTransport R P d).asIso.hom) (δ.linear B b y)
  have hz := congrArg (fun z : toralAlgebra R X →ₐ[R] B => F.map (CommAlgCat.ofHom z).op)
    (dilateToralPoint_transport R P B d⁻¹ b.val y)
  refine hy.trans ((he _).trans (hz.symm.trans ?_))
  refine (δ.linear B b (y.comp (toralTransport R P d⁻¹))).symm.trans ?_
  exact congrArg (δ.spaceAction.act _) (he y).symm

/-- Dilation commutes with every automorphism of the root datum. -/
theorem scalar_transport (δ : ToralDilation R P) (d : P.Aut) {T : Over (Spec (.of R))}
    (t : T ⟶ (Gm (Spec (.of R))).X) (x : T ⟶ toralSpace R X) :
    δ.spaceAction.act t x ≫ (toralSpaceTransport R P d).asIso.hom =
      δ.spaceAction.act t (x ≫ (toralSpaceTransport R P d).asIso.hom) := by
  apply over_hom_ext (R := R)
  intro B _ _ g
  rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality, ← Category.assoc]
  exact scalar_transport_affine δ d B _ _

end ToralDilation

attribute [local instance] finite_weylGroup

namespace ToralTwist.Weyl

variable {Θ : Type v} [Group Θ] {S : Scheme.{u}} {ρ : EtaleRightTorsor S Θ}
  {f : S ⟶ Spec (.of R)} {a : Θ →* P.Aut} {A : ToralTwist f ρ a} {δ : ToralDilation R P}
  (W : A.Weyl) (E : A.Dilation δ)

private lemma point_scalar {T : Over S} (s : ρ.F.obj (op T)) (w : P.weylGroup)
    (t : T ⟶ (Gm S).X) (x : T ⟶ A.space.bundle) :
    W.action.act (W.chart s (ConstantFinite.point T w)) (E.spaceAction.act t x) =
      E.spaceAction.act t (W.action.act (W.chart s (ConstantFinite.point T w)) x) := by
  obtain ⟨y, rfl⟩ := (A.space.chart s).surjective x
  rw [E.space_chart, W.action_chart, W.action_chart, E.space_chart]
  unfold relativeAct
  rw [← Adjunction.homEquiv_naturality_right, δ.scalar_transport,
    Adjunction.homEquiv_naturality_right_symm]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The outer twist of the Weyl group acts by maps commuting with dilation,
also for nonconstant sections of the group. -/
theorem commutes : (Hitchin.Dilation.ofGm E.spaceAction).Commutes W.action := by
  intro T r h x
  simp only [Hitchin.Dilation.ofGm_act]
  let t := (Gm.pointsEquiv S T).symm r
  apply ρ.hom_ext
  intro U g s
  rw [SchemeAction.naturality, SchemeAction.naturality, SchemeAction.naturality,
    SchemeAction.naturality]
  obtain ⟨v, hv⟩ := (W.chart s).surjective (g ≫ h)
  let C := (ConstantFinite.group S P.weylGroup).X
  let e := ρ.F.map (snd C U).op s
  let z := snd C U ≫ g ≫ x
  let b := snd C U ≫ g ≫ t
  let w := W.chart e (fst C U)
  have hw : W.action.act w (E.spaceAction.act b z) = E.spaceAction.act b (W.action.act w z) := by
    apply ConstantFinite.component_ext
    intro q
    unfold w
    rw [SchemeAction.naturality, SchemeAction.naturality, SchemeAction.naturality,
      SchemeAction.naturality, W.naturality, lift_fst]
    exact W.point_scalar E _ q _ _
  have he := congrArg (fun k => lift v (𝟙 U) ≫ k) hw
  dsimp only [w, b, z, e] at he
  rw [SchemeAction.naturality, SchemeAction.naturality, SchemeAction.naturality,
    SchemeAction.naturality, W.naturality, lift_fst, lift_snd_assoc, Category.id_comp,
    lift_snd_assoc, Category.id_comp, ← Functor.map_comp_apply, ← op_comp, lift_snd, op_id,
    Functor.map_id_apply, hv] at he
  exact he

variable (D : LineBundle S)

/-- The relative Weyl group acts on the toral bundle twisted by the line bundle. -/
@[instance_reducible] def twistedAction : SchemeAction W.group (E.twistedSpace D) :=
  Hitchin.Dilation.Commutes.action (W.commutes E) (scalarTwist _ D)

theorem twistedAction_chart {Z : Over S} (r : LineFrame D Z) (w : Z ⟶ W.group.X)
    (x : Z ⟶ E.twistedSpace D) :
    let τ := scalarTwist (Hitchin.Dilation.ofGm E.spaceAction) D
    τ.chart r ((W.twistedAction E D).act w x) = W.action.act w (τ.chart r x) :=
  Hitchin.Dilation.Commutes.action_chart (W.commutes E) _ r w x

theorem twistedAction_invariant : (W.twistedAction E D).IsInvariant (E.twistedCover D) :=
  Hitchin.Dilation.Commutes.invariant (W.commutes E) (scalarTwist _ D) (scalarTwist _ D) E.cover_equivariant
    (fun _ w x => W.act_cover w x)

end ToralTwist.Weyl

end Langlands.Ngo
