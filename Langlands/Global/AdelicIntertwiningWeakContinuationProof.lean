import Langlands.Analysis.Meromorphic.ContinuationPrincipleHolomorphicProof
import Langlands.Global.AdelicEisensteinAnalyticSystemReduction
import Langlands.Global.AdelicEisensteinContinuationReduction
import Langlands.Global.AdelicEisensteinSystemDominationProof
import Langlands.Global.AdelicIntertwiningDifferenceProof
import Langlands.Global.AdelicIntertwiningWeakContinuationReduction
import Langlands.Global.AdelicLocalFinitenessProof

/-! # Meromorphic continuation of intertwining operators in the topology of pointwise convergence

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37
(2024), §8.5, pp. 224–225, deduce the meromorphic continuation of the intertwining operators
`M(w, λ)φ` from that of the Eisenstein series. This module proves the Library form of that
result, `IntertwiningWeakMeromorphicContinuationStatement`, by applying
`intertwiningWeakMeromorphicContinuation_of_difference` to proofs of its two premises. -/

universe u

namespace Langlands.Global

/-- Meromorphic continuation of intertwining operators in the topology of pointwise convergence
(Bernstein–Lapid §8.5): a proof of `IntertwiningWeakMeromorphicContinuationStatement`.

The first premise of `intertwiningWeakMeromorphicContinuation_of_difference`, the meromorphic
continuation of Eisenstein series, is obtained from `uniformGrowthLocalFiniteness` and
`eisensteinSystemDomination` by `eisensteinAnalyticSystem_of_localFiniteness_of_domination` and
then from `meromorphicContinuationHolomorphic` by
`eisensteinMeromorphicContinuation_of_analyticSystem`. The second premise is
`intertwiningConstantTermDifference`. -/
theorem intertwiningWeakMeromorphicContinuation :
    IntertwiningWeakMeromorphicContinuationStatement.{u} :=
  intertwiningWeakMeromorphicContinuation_of_difference
    (eisensteinMeromorphicContinuation_of_analyticSystem
      Langlands.Analysis.Meromorphic.meromorphicContinuationHolomorphic
      (eisensteinAnalyticSystem_of_localFiniteness_of_domination
        uniformGrowthLocalFiniteness eisensteinSystemDomination))
    intertwiningConstantTermDifference

end Langlands.Global
