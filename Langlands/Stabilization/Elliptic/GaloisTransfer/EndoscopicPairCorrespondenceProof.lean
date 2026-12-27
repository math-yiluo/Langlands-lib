import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondenceReductionProof
import Langlands.Stabilization.Elliptic.GaloisTripleComparisonReductionProof
import Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof
import Langlands.Stabilization.Elliptic.DualIsomorphismRealizationProof

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

/-- Kottwitz, Lemma 9.7, for a regular elliptic pair with a given preimage. -/
theorem endoscopicPairCorrespondence : EndoscopicPairCorrespondenceStatement := by
  intro F _ _ G L M hqs _ p A z hz
  exact PairCorrespondence.of_comparison M hqs.isConnectedReductive p A z hz
    (ExtensionDatum.out_finite UntwistedOutFiniteProof.untwistedOutFinite A.D
      M.algebraic M.reductive).1
    (galoisTripleComparisonReduction dualIsomorphismRealization A)

end Langlands.Stabilization.Elliptic.GaloisTransfer
