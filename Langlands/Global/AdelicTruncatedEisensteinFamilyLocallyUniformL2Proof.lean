import Langlands.Global.AdelicTruncatedEisensteinFamilyLocallyUniformL2Reduction
import Langlands.Global.AdelicEisensteinContinuationReduction
import Langlands.Global.AdelicEisensteinAnalyticSystemReduction
import Langlands.Global.AdelicLocalFinitenessProof
import Langlands.Global.AdelicEisensteinSystemDominationProof
import Langlands.Analysis.Meromorphic.ContinuationPrincipleHolomorphicProof

/-! # Compact-uniform square integrability of truncated holomorphic Eisenstein families -/

set_option autoImplicit false

namespace Langlands.Global

/-- Truncated holomorphic Eisenstein families have squared `L²` norms on the norm-one quotient
bounded uniformly on compact sets of imaginary parameters and of regular truncation parameters. -/
theorem localTruncatedEisensteinFamilyLocallyUniformL2 :
    LocalTruncatedEisensteinFamilyLocallyUniformL2Statement :=
  localTruncatedEisensteinFamilyLocallyUniformL2_of_continuation
    (eisensteinMeromorphicContinuation_of_analyticSystem
      Langlands.Analysis.Meromorphic.meromorphicContinuationHolomorphic
      (eisensteinAnalyticSystem_of_localFiniteness_of_domination uniformGrowthLocalFiniteness
        eisensteinSystemDomination.{0}))

end Langlands.Global
