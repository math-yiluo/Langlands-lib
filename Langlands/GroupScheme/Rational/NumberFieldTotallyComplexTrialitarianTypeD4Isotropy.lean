import Langlands.GroupScheme.Rational.NumberFieldTrialitarianTypeD4Isotropy
import Langlands.GroupScheme.Rational.TrialitarianQuadraticQuasiSplitProof
import Langlands.GroupScheme.Rational.TotallyComplexQuasiSplitTrialitarianProof

/-! # Trialitarian D4 isotropy over totally complex number fields -/

universe u

namespace Langlands.GroupScheme

/-- Trialitarian groups have positive split rank over totally complex number fields. -/
theorem numberFieldTotallyComplexTrialitarianTypeD4Isotropy :
    NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u} :=
  numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit
    (numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing
      totallyComplexQuasiSplitTrialitarianCocycleVanishing)

end Langlands.GroupScheme
