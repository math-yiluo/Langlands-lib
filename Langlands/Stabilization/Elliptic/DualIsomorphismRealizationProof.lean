import Langlands.Stabilization.Elliptic.DualIsomorphismRealizationReductionProof
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof
import Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationProof

namespace Langlands.Stabilization.Elliptic

/-- An isomorphism of quasi-split groups realizes the given matrix conjugation of
their L-groups on all maximal tori. -/
theorem dualIsomorphismRealization : DualIsomorphismRealizationStatement :=
  dualIsomorphismRealizationReduction StandardModel.matrixMaximalTorusConjugacy
    GroupScheme.quasiSplitPinnedRealization.{0}

end Langlands.Stabilization.Elliptic
