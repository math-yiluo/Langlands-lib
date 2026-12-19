import Langlands.Ngo.Hitchin.PointedTorsor
import Langlands.Ngo.Hitchin.TwistedWeylAction
import Langlands.Ngo.ToralTwistTorsor

/-! # Simple transitivity on the toral cover twisted by a line bundle -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

universe u v w z

namespace Langlands.Ngo.Hitchin

/-- On the twisted regular semisimple open any two lifts of a parameter
on a test scheme differ by a unique section of the relative Weyl group. -/
def TwistedWeylTorsorStatement : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
    {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M] {I : Type w} [Finite I]
    {N : Type z} [AddCommGroup N] {R : RootDatum I M N} {f : X.left ⟶ Spec (.of k)}
    {a : Θ →* R.Aut} {A : ToralTwist f ρ a} {d : ToralDilation k R}
    (E : A.Dilation d) (D : LineBundle X.left) (W : A.Weyl),
    W.SimplyTransitive →
      SimplyTransitiveOver X (E.twistedRegular D) (E.twistedCover D) (W.twistedAction E D)

end Langlands.Ngo.Hitchin
