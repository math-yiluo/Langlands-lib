import Langlands.Correspondence.Laumon.LocalFourierChartComparisonProof
import Langlands.Correspondence.Laumon.LocalTameFourierAssembly
import Langlands.Correspondence.Laumon.LocalFourierExactProof
import Langlands.Correspondence.Laumon.LocalFourierConcentrationProof
import Langlands.Correspondence.Laumon.TameLocalFourierConstantExtensionProof
import Langlands.Correspondence.Laumon.LocalFourierTameCharacterProof
import Langlands.Correspondence.Laumon.TraitSpecializationTriangleProof
import Langlands.Correspondence.Laumon.LocalFourierBaseLineTensorProof
import Langlands.Correspondence.Laumon.LocalFourierInfinityInfinityVanishingReduction
import Langlands.Correspondence.Laumon.FourierLocalRankProof
import Langlands.Correspondence.Laumon.StationaryPhaseProof
import Langlands.Correspondence.Laumon.LocalFourierInfinityFactors

/-!
# The phases `(∞,∞')` and `(∞',∞)` vanish on slopes at most one

Proof of `LocalFourierInfinityInfinityVanishingStatement` (Laumon (1987), (2.5.4)): the
implication `localFourierInfinityInfinityVanishingReduction` of
`Langlands.Correspondence.Laumon.LocalFourierInfinityInfinityVanishingReduction` applied to proofs
of its four premises. The third premise, `LocalFourierInfinityFactorsStatement`, is
`localFourierInfinityFactors_of_chartComparison` (module
`Langlands.Correspondence.Laumon.LocalFourierInfinityFactors`) applied to
`localFourierChartComparison_proof`; the fourth, `LocalFourierTameVanishingStatement`, is the term
`localFourierTameVanishingAssembly localFourierExact localFourierConcentration
tameLocalFourierConstantExtension localFourierTameCharacter traitSpecializationTriangleExists
localFourierBaseLineTensor` (module `Langlands.Correspondence.Laumon.LocalTameFourierAssembly`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The phases `(∞,∞')` and `(∞',∞)` kill lisse inputs whose slopes are all at most one**
(Laumon (1987), (2.5.4)) (`LocalFourierInfinityInfinityVanishingStatement`); from
`localFourierInfinityInfinityVanishingReduction` and the proofs of its premises. -/
theorem localFourierInfinityInfinityVanishing :
    LocalFourierInfinityInfinityVanishingStatement.{u} :=
  localFourierInfinityInfinityVanishingReduction fourierLocalRank fourierInfinityStationaryPhase
    (localFourierInfinityFactors_of_chartComparison localFourierChartComparison_proof)
    (localFourierTameVanishingAssembly localFourierExact localFourierConcentration
      tameLocalFourierConstantExtension localFourierTameCharacter
      traitSpecializationTriangleExists localFourierBaseLineTensor)

end Langlands.Henniart.Laumon
