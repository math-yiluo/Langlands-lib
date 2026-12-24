import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondence

/-! # Reduction of the regular pair correspondence to comparison of triples -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

/-- The realization and inner comparison of triple isomorphisms suffice for
both the preimage criterion and the explicit outer transport bijection. -/
def EndoscopicPairCorrespondenceReductionStatement : Prop :=
  GaloisEllipticTripleStatement → EndoscopicPairCorrespondenceStatement

end Langlands.Stabilization.Elliptic.GaloisTransfer
