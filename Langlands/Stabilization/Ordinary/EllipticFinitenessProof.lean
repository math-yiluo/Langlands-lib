import Langlands.Stabilization.Ordinary.EllipticFinitenessReductionProof
import Langlands.Stabilization.Ordinary.UnramifiedOpenSubgroupsProof
import Langlands.Stabilization.StandardModel.MatrixSemisimpleTorusProof
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof

namespace Langlands.Stabilization.Ordinary

open Langlands.Stabilization.StandardModel

/-- Finiteness of the ordinary elliptic endoscopic classes unramified outside `V`. -/
theorem ellipticFiniteness : EllipticFinitenessStatement :=
  ellipticFinitenessReduction matrixMaximalTorusConjugacy matrixSemisimpleMaximalTorus
    unramifiedOpenSubgroupsFinite

end Langlands.Stabilization.Ordinary
