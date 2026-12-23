import Langlands.Stabilization.Elliptic.DualModel

/-! # The kernel of restriction to the simply connected torus in a dual model -/

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.Generic

set_option autoImplicit false

/-- A dual torus point belongs to the ambient dual centre exactly when it is
trivial on the cocharacters of the simply connected preimage torus. -/
def DualModelCentreStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L),
    IsConnectedReductive G → ∀ (a : Choice F G) (z : TorusDualPoints a),
      M.embed a z ∈ Endoscopy.Data.center L ↔ toScDual a z = 1

end Langlands.Stabilization.Elliptic
