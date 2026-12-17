import Langlands.Ngo.Nonstandard.ToralDescent
import Langlands.Ngo.PointedMonodromy
import Langlands.Ngo.Nonstandard.WeylMonodromy

/-! # Comparison of the twisted Weyl actions and pointed monodromy -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

attribute [local instance] finite_weylGroup

/-- A group scheme isomorphism induces the given Weyl equivalence in each frame. -/
def IsWeylTwistIso {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (e : A.datum.weylGroup ≃* B.datum.weylGroup) {R : Type u} [CommRing R] {S : Scheme.{u}}
    {f : S ⟶ Spec (CommRingCat.of R)} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
    {a : D →* A.datum.Aut} {b : D →* B.datum.Aut} {M : ToralTwist f ρ a} {N : ToralTwist f ρ b}
    (W : M.Weyl) (V : N.Weyl) (p : W.group ≅ V.group) : Prop :=
  ∀ {T : Over S} (s : ρ.F.obj (op T)) (w : A.datum.weylGroup),
    W.chart s (ConstantFinite.point T w) ≫ p.hom.hom.hom = V.chart s (ConstantFinite.point T (e w))

/-- An equivariant identification of Weyl groups descends uniquely over a common torsor. -/
def WeylTwistIsoStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (e : A.datum.weylGroup ≃* B.datum.weylGroup) {R : Type u} [CommRing R] {S : Scheme.{u}}
    {f : S ⟶ Spec (CommRingCat.of R)} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
    {a : D →* A.datum.Aut} {b : D →* B.datum.Aut} {M : ToralTwist f ρ a} {N : ToralTwist f ρ b}
    (W : M.Weyl) (V : N.Weyl) : Prop :=
  (∀ d, (weylAction a d).trans e = e.trans (weylAction b d)) →
  ∃! p : W.group ≅ V.group, IsWeylTwistIso (A := A) (B := B) e W V p

/-- The Cartan comparison intertwines the two actions on every test scheme. -/
def PairedWeylActionStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    {R : Type u} [CommRing R] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of R)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} (W : M.Weyl) (V : N.Weyl)
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    (p : W.group ≅ V.group) : Prop :=
  IsUnit (secondIndex ψ : R) → IntertwinesWeyl ψ e → IsPairedTwistIso ψ M N g h →
  IsWeylTwistIso (A := A) (B := B) e W V p →
  ∀ {T : Over S} (w : T ⟶ W.group.X) (x : T ⟶ M.space.bundle),
    W.action.act w x ≫ g.hom = V.action.act (w ≫ p.hom.hom.hom) (x ≫ g.hom)

/-- On pointed monodromy, the comparison applies the Weyl equivalence to the first
coordinate and leaves the outer coordinate unchanged. -/
def PairedPointedMonodromyStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    {R : Type u} [CommRing R] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of R)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} (W : M.Weyl) (V : N.Weyl)
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    (E : A.datum.weylGroup ⋊[weylAction a] D ≃* B.datum.weylGroup ⋊[weylAction b] D) : Prop :=
  IsUnit (secondIndex ψ : R) → IntertwinesWeyl ψ e → IsPairedTwistIso ψ M N g h →
  (∀ q, (E q).left = e q.left ∧ (E q).right = q.right) →
  ∀ {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] (r : Spec (CommRingCat.of F) ⟶ S)
    (s : ρ.F.obj (op (geometricTest r Ω))) (x : geometricTest r Ω ⟶ M.space.bundle)
    (π : (Ω ≃ₐ[F] Ω) →* A.datum.weylGroup ⋊[weylAction a] D),
    W.IsPointedMonodromy r s x π → V.IsPointedMonodromy r s (x ≫ g.hom) (E.toMonoidHom.comp π)

end Langlands.Ngo.Nonstandard
