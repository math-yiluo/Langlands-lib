import Langlands.Stabilization.Elliptic.DualModel

/-! # Ellipticity under a rational comparison of maximal tori -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Galois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A rational torus whose dual embedding agrees with that of an elliptic
torus in a larger dual group is itself elliptic. -/
def PairEllipticityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    {L R : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (N : DualModel F H R),
    IsConnectedReductive H → ∀ (a : Choice F G) (b : Choice F H),
    (∀ v : TorusDualPoints a, toScDual a v = 1 → M.embed a v ∈ Endoscopy.Data.center L) →
    ∀ (f : b.torus ≅ a.torus) (j : ComplexGL R.n →* ComplexGL L.n),
      Function.Injective j → (∀ x ∈ R.dual, j x ∈ L.dual) →
      (∀ z, j (N.embed b (dualPullback b a
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom) z)) =
        M.embed a z) → IsEllipticTorus a → IsEllipticTorus b

end Langlands.Stabilization.Elliptic
