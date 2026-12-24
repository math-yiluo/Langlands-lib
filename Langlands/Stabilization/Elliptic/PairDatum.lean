import Langlands.Stabilization.Elliptic.PairExtension
import Langlands.Stabilization.Elliptic.GaloisTriple

/-! # An elliptic Galois datum realizing a Kottwitz element -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Galois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The datum attached to a Kottwitz element has the chosen torus in its dual
and contains lifts inducing the specified action on that torus. -/
def PairDatumStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (a : Choice F G),
    IsEllipticTorus a →
    (∀ v : TorusDualPoints a, toScDual a v = 1 → M.embed a v ∈ Endoscopy.Data.center L) →
    ∀ κ : kottwitzGroup a, ∃ (D : GaloisEllipticDatum F L) (u : TorusDualPoints a),
      toScDual a u = κ.val.val ∧ D.D.s = M.embed a u ∧ (M.embed a).range ≤ D.D.dual ∧
      ∀ σ : Gal(AlgebraicClosure F/F), ∃ g : ComplexGL L.n, (g, σ) ∈ D.D.group ∧
        ∀ z, g * M.embed a z * g⁻¹ = M.embed a (PairLift.act a σ z)

end Langlands.Stabilization.Elliptic
