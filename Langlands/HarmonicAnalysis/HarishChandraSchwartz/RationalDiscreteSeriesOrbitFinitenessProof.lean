import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCompactIwasawaFinitenessReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalIwasawaCompactExistenceProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalFixedCoefficientLiftingProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCentralProjectionFiniteProof

/-! # Waldspurger's Theorem VIII.1.2 on actual rational points

The proof of `RationalDiscreteSeriesOrbitFinitenessStatement`: for every connected reductive
group `G` over a nonarchimedean local field `F` and every compact open subgroup `H` of `G(F)`,
the set of unitary unramified twist orbits of discrete-series classes of `G(F)` having a
nonzero `H`-fixed vector is finite.
-/

universe u uV

namespace Langlands.HarishChandraSchwartz

/-- **Waldspurger, Théorème VIII.1.2** on actual rational points: the proposition
`RationalDiscreteSeriesOrbitFinitenessStatement` holds. -/
theorem rationalDiscreteSeriesOrbitFiniteness :
    RationalDiscreteSeriesOrbitFinitenessStatement.{u, uV} :=
  rationalDiscreteSeriesOrbitFiniteness_of_compactIwasawaCuspidalInputs
    rationalIwasawaCompactExistence rationalCuspidalCentralProjectionFinite
    rationalCuspidalFixedCoefficientLifting

end Langlands.HarishChandraSchwartz
