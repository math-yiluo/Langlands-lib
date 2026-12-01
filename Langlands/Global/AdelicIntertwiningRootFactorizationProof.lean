import Langlands.Global.AdelicIntertwiningRootFactorizationAssembly
import Langlands.Global.AdelicIntertwiningContinuationProof
import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.AdelicIntertwiningStandardizationProof
import Langlands.Global.AdelicIntertwiningElementaryChainProof

universe u

namespace Langlands.Global

/-- Root factorization of continued intertwining operators over number fields
(Bernstein–Lapid, §8.6). Meromorphic continuation and the cocycle relation along
the elementary chain give the factorization after standardization. -/
theorem intertwiningRootFactorization : IntertwiningRootFactorizationStatement.{u} :=
  intertwiningRootFactorization_of_inputs intertwiningMeromorphicContinuation
    intertwiningCocycle intertwiningStandardization intertwiningElementaryChain

end Langlands.Global
