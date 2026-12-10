import Langlands.Analysis.Meromorphic.ContinuationPrincipleHolomorphicProof
import Langlands.Covering.CentralCoverEisensteinAnalyticSystemReduction
import Langlands.Covering.CentralCoverEisensteinContinuationReduction
import Langlands.Covering.CentralCoverEisensteinSystemDomination

/-! Fréchet meromorphic continuation of Eisenstein series on finite central coverings. -/

universe u v

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic

/-- Bernstein–Lapid, Theorem 2.3 (1) in the Fréchet form of the corollary of §8.6,
on finite central coverings over number fields. -/
theorem coverEisensteinMeromorphicContinuation : CoverEisensteinMeromorphicContinuationStatement.{u,v} :=
  coverEisensteinMeromorphicContinuation_of_analyticSystem meromorphicContinuationHolomorphic
    (coverEisensteinAnalyticSystem_of_localFiniteness_of_domination coverLocalFiniteness
      coverEisensteinSystemDomination)

end Langlands.Covering.CentralCover
