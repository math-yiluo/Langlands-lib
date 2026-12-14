import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedEllipticReduction
import Langlands.BaseChange.CyclicInductionKappaLiftEllipticProof
import Langlands.BaseChange.CyclicInductionKappaEllipticGenericTemperedProof
import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftProof

/-!
# `κ`-lifts of square-integrable representations are tempered

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
5.3, Corollary 2 (printed p. 152) states that an irreducible admissible `κ`-lift of an irreducible
square-integrable representation of `GL_m(E)` is tempered. This module proves
`CyclicInductionDiscreteSeriesTemperedStatement` by applying the reduction
`cyclicInductionDiscreteSeriesTempered_of_elliptic` to lift existence (`cyclicInductionDiscreteSeriesLift`,
Theorem 8.1 (A)(i)), `κ`-ellipticity of `κ`-lifts of discrete series
(`cyclicInductionKappaLiftElliptic`, (3.11) with Proposition 5.2) and temperedness of
unitarizable generic `κ`-elliptic representations (`cyclicInductionKappaEllipticGenericTempered`,
Lemma 5.3 and Corollary 1). See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u v uV uW

/-- Henniart–Herb 5.3, Corollary 2 states that every irreducible admissible `κ`-lift of an irreducible
square-integrable representation is tempered, at the universes `u` of the base field, `v` of the
extension field, `uV` of the space of the lift and `uW` of the space of the discrete series. -/
theorem cyclicInductionDiscreteSeriesTempered :
    CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW} :=
  cyclicInductionDiscreteSeriesTempered_of_elliptic.{u, v, uV, uW}
    cyclicInductionDiscreteSeriesLift.{u, v, uV, uW}
    cyclicInductionKappaLiftElliptic.{u, v, uV, uW}
    cyclicInductionKappaEllipticGenericTempered.{u, v, uV}

end Langlands.BaseChange
