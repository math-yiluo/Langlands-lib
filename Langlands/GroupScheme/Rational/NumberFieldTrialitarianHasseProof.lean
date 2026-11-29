import Langlands.GroupScheme.Rational.NumberFieldTrialitarianHasseReduction
import Langlands.GroupScheme.Rational.TotallyComplexQuasiSplitTrialitarianProof

/-! # The number-field Hasse kernel for trialitarian groups of type D₄ -/

universe u

namespace Langlands.GroupScheme

/-- A finite Galois cover cocycle of a simply connected, absolutely almost-simple
trialitarian group over a number field is trivial if it is trivial at every place. -/
theorem numberFieldTrialitarianTypeDHasse : NumberFieldTrialitarianTypeDHasseStatement.{u} :=
  numberFieldTrialitarianTypeDHasse_of_quadratic_reduction
    totallyComplexQuasiSplitTrialitarianCocycleVanishing

end Langlands.GroupScheme
