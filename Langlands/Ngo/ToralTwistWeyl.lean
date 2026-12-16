import Langlands.Ngo.ToralTwistDilation
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Ngo.WeylAction
import Langlands.GroupScheme.ConstantFinite

/-! # The outer twist of the Weyl group and its action on the Cartan -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : D →* P.Aut} [Finite I]

attribute [local instance] finite_weylGroup

namespace ToralTwist

/-- The Weyl group after twisting. Each frame gives group isomorphisms on all test
schemes. Their transition and the action are specified on the constant sections. -/
structure Weyl (A : ToralTwist f ρ a) where
  group : GroupScheme S
  finite : IsFinite group.X.hom
  etale : Etale group.X.hom
  chart {T : Over S} : ρ.F.obj (op T) →
    ((T ⟶ (ConstantFinite.group S P.weylGroup).X) ≃* (T ⟶ group.X))
  naturality {U T : Over S} (g : U ⟶ T) (s : ρ.F.obj (op T))
      (w : T ⟶ (ConstantFinite.group S P.weylGroup).X) :
    g ≫ chart s w = chart (ρ.F.map g.op s) (g ≫ w)
  changeFrame {T : Over S} (s : ρ.F.obj (op T)) (d : D) (w : P.weylGroup) :
    chart (ρ.act s (LocallyConstant.const T.left d)) (ConstantFinite.point T w) =
      chart s (ConstantFinite.point T (weylAction a d w))
  action : SchemeAction group A.space.bundle
  action_chart {T : Over S} (s : ρ.F.obj (op T)) (w : P.weylGroup)
      (x : T ⟶ (Over.pullback f).obj (toralSpace R X)) :
    action.act (chart s (ConstantFinite.point T w)) (A.space.chart s x) =
      A.space.chart s (x ≫ (Over.pullback f).map (toralSpaceTransport R P w.val).asIso.hom)

variable {A : ToralTwist f ρ a} (W : A.Weyl)

namespace Weyl

/-- In a frame, constant Weyl translations preserve the quotient. -/
theorem point_cover {T : Over S} (s : ρ.F.obj (op T)) (w : P.weylGroup)
    (x : T ⟶ A.space.bundle) :
    W.action.act (W.chart s (ConstantFinite.point T w)) x ≫ A.cover = x ≫ A.cover := by
  obtain ⟨y, rfl⟩ := (A.space.chart s).surjective x
  rw [W.action_chart, A.cover_chart, A.cover_chart, Category.assoc, ← Functor.map_comp,
    toralSpaceTransport_cover, toralBaseTransport_weyl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The quotient is invariant for arbitrary sections of the twisted group, including
on disconnected test schemes. -/
theorem act_cover {T : Over S} (w : T ⟶ W.group.X) (x : T ⟶ A.space.bundle) :
    W.action.act w x ≫ A.cover = x ≫ A.cover := by
  apply ρ.hom_ext
  intro U g s
  rw [← Category.assoc, SchemeAction.naturality, ← Category.assoc]
  obtain ⟨v, hv⟩ := (W.chart s).surjective (g ≫ w)
  let C := (ConstantFinite.group S P.weylGroup).X
  let e := ρ.F.map (snd C U).op s
  have h : W.action.act (W.chart e (fst C U)) (snd C U ≫ g ≫ x) ≫ A.cover =
      (snd C U ≫ g ≫ x) ≫ A.cover := by
    apply ConstantFinite.component_ext
    intro b
    rw [← Category.assoc, SchemeAction.naturality, W.naturality, lift_fst,
      lift_snd_assoc, Category.id_comp, ← Category.assoc, lift_snd_assoc, Category.id_comp]
    exact W.point_cover _ _ _
  have h' := congrArg (fun k => lift v (𝟙 U) ≫ k) h
  dsimp only [e] at h'
  rw [← Category.assoc, SchemeAction.naturality, W.naturality, lift_fst, lift_snd_assoc,
    Category.id_comp, ← Category.assoc, lift_snd_assoc, Category.id_comp,
    ← Functor.map_comp_apply, ← op_comp, lift_snd, op_id, Functor.map_id_apply, hv] at h'
  exact h'

/-- Invariance written directly on the product over the base scheme. -/
theorem invariant : W.action.hom ≫ A.cover = snd W.group.X A.space.bundle ≫ A.cover := by
  have h := W.act_cover (fst W.group.X A.space.bundle) (snd W.group.X A.space.bundle)
  rwa [SchemeAction.act, lift_fst_snd, Category.id_comp] at h

end Weyl
end ToralTwist

/-- Existence of the twisted finite étale Weyl group with its prescribed action. -/
def ToralTwistWeylStatement : Prop :=
  ∀ {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} [Finite I]
    {Y : Type z} [AddCommGroup Y] {P : RootDatum I X Y} {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) {D : Type v} [Group D]
    (ρ : EtaleRightTorsor S D) (a : D →* P.Aut) (A : ToralTwist f ρ a), Nonempty A.Weyl

end Langlands.Ngo
