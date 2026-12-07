import Langlands.TraceFormula.CyclicStableCuspidalDescentFibreAtNonsplitPlacesProof

/-! # Proof of restricted cyclic stable descent with its fibre at the CM conjugate pair -/

namespace Langlands.Automorphic.Unramified

universe uF uE uV uW

/-- Stable cuspidal descent with its fibre of norm-kernel twists, at a CM field and a place
`v₀ ≠ c(v₀)` together with its complex conjugate: the specialization of the statement at two
non-split supercuspidal places. -/
theorem restrictedCyclicStableDescentFibre :
    RestrictedCyclicStableDescentFibreStatement.{uF, uE, uV, uW} :=
  Langlands.TraceFormula.restrictedCyclicStableDescentFibre_of_nonsplitPlaces.{uF, uE, uV, uW}
    Langlands.TraceFormula.cyclicStableCuspidalDescentFibreAtNonsplitPlaces.{uF, uE, uV, uW}

end Langlands.Automorphic.Unramified
