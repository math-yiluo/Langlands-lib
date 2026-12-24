import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer

/-! # Uniqueness of the regular pair coming from an endoscopic class -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- At most one regular pair, a strongly regular elliptic rational stable class of `G`
together with an element of its Kottwitz group, comes from a given endoscopic class.
This is the uniqueness half of `RegularTransferStatement`; it assumes neither that `G`
is quasi-split nor that its derived groups are simply connected. -/
def RegularPairUniquenessStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L)
    (A : GaloisEllipticTriple F L) (z : EndoscopicClasses M A) (p p' : RegularPair F G),
    ComesFrom M A z p → ComesFrom M A z p' → p = p'

end Langlands.Stabilization.Elliptic.GaloisTransfer
