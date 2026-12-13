import Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma
import Langlands.BaseChange.CyclicInductionFundamentalLemma

/-!
# Cuspidal weak-induction globalization of discrete-series `κ`-lifts

This module proves `CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement`
(Henniart–Herb 1995, the global realization used in §8.14) by applying the reduction
`cyclicInductionDiscreteSeriesWeakInductionGlobalization_of_fibreTraceIdentity` to the proof of
the fibre trace identity obtained from the fundamental lemma at the auxiliary places.
-/

universe u v uV uW

namespace Langlands.BaseChange

/-- In Henniart–Herb §8.14, a discrete series `τ` of `GL_{r+1}(E)` and an irreducible admissible
`κ`-lift `π` of `τ` are the components at the globalizing places of cuspidal representations over
`L` and over `K` whose classes correspond by weak automorphic induction. -/
theorem cyclicInductionDiscreteSeriesWeakInductionGlobalization :
    CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement.{u, v, uV, uW} :=
  cyclicInductionDiscreteSeriesWeakInductionGlobalization_of_fibreTraceIdentity.{u, v, uV, uW}
    (cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma.{u, v, uW}
      cyclicInductionFundamentalLemma.{0, 0})

end Langlands.BaseChange
