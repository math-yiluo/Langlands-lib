import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer

/-! # Realization of a regular elliptic pair by an endoscopic class -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.Generic

set_option autoImplicit false

/-- Existence in Kottwitz (1986), Lemma 9.7, in the strongly regular case. -/
def EndoscopicPairExistenceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L),
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ p : RegularPair F G, ∃ (A : GaloisEllipticTriple F L) (z : EndoscopicClasses M A), ComesFrom M A z p

end Langlands.Stabilization.Elliptic.GaloisTransfer
