import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesProof

/-! # Restricted cyclic automorphic induction at a conjugate pair of places -/

namespace Langlands.Automorphic.Unramified

universe uF uE uV uW

/-- Weak automorphic induction of a cuspidal class with the restricted hypotheses
at a pair of conjugate finite places of a CM field. -/
theorem restrictedCyclicRegularInduction :
    RestrictedCyclicRegularInductionStatement.{uF, uE, uV, uW} :=
  Langlands.TraceFormula.restrictedCyclicRegularInduction_of_nonsplitPlaces.{uF, uE, uV, uW}
    Langlands.TraceFormula.cyclicRegularInductionAtNonsplitPlaces.{uF, uE, uV, uW}

end Langlands.Automorphic.Unramified
