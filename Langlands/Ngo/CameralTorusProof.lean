import Langlands.Ngo.CameralFrames
import Langlands.Ngo.CameralLocalLifts
import Langlands.Ngo.CameralTorusDescent
import Langlands.Ngo.AffineTwistProof
import Langlands.Ngo.ToralTwistTorsorProof

/-! # Existence of the cameral torus over a regular parameter -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme

namespace Langlands.Ngo

universe u v w z

/-- The cameral torus exists once the twisted Weyl group acts simply transitively on lifts of
regular points. -/
theorem cameralTorus_of_torsor (hT : ToralTwistTorsorStatement.{u, v, w, z}) :
    CameralTorusStatement.{u, v, w, z} := by
  intro k _ X _ _ _ I _ Y _ _ _ P _ b hk S f D _ ρ a A W B r c hc
  exact ToralTwist.cameralTorus_of_frames affineTwist.{u, max u v w z} W c
    (ToralTwist.pairTorsor W c (hT k P b hk f ρ a A W) hc
      (ToralTwist.locally_frame_lift b hk c hc))
    ToralTwist.mkPair (fun _ _ _ => rfl) (ToralTwist.pairAct_const W)

/-- **Existence of the cameral torus.** Every regular parameter carries a relative torus over the
cameral cover with the prescribed evaluation charts, compatible with change of frame and lift and
natural in the test scheme. -/
theorem cameralTorus : CameralTorusStatement.{u, v, w, z} :=
  cameralTorus_of_torsor toralTwistTorsor.{u, v, w, z}

end Langlands.Ngo
