import Langlands.Correspondence.Laumon.FourierZeroExtendedShiftTameProof
import Langlands.Correspondence.Laumon.FourierZeroExtensionRanksProof
import Langlands.Correspondence.Laumon.LocalFourierRankSwanReduction
import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyReduction
import Langlands.Correspondence.Laumon.LocalFourierGlobalStalkVanishingReduction
import Langlands.Correspondence.Laumon.LocalFourierGlobalRankSwanReduction

/-!
# Rank and Swan conductor of `F^(0,∞')`

Proof of `LocalFourierZeroInfinityRankSwanStatement` (Laumon (1987), (2.4.3)(i) b), (2.5.5)):
the implication `localFourierZeroInfinityRankSwanReduction` of
`Langlands.Correspondence.Laumon.LocalFourierRankSwanReduction` applied to proofs of its two
premises, each obtained from a published implication:

* `LocalFourierZeroInfinityGlobalMonodromyStatement` is
  `localFourierZeroInfinityGlobalMonodromyReduction` (module
  `Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyReduction`) applied to
  `fourierInfinityStationaryPhase`, `infiniteFourierTargetMonodromy`,
  `infiniteFourierGmSingularPoints`, `localFourierZeroInfinityGlobalStalk` and a proof of
  `LocalFourierInfinityInfinityGlobalVanishingStatement`, namely
  `localFourierInfinityInfinityGlobalVanishingReduction` (module
  `Langlands.Correspondence.Laumon.LocalFourierGlobalStalkVanishingReduction`) applied to
  `localFourierChartComparison_proof` and the tame vanishing term
  `localFourierTameVanishingAssembly localFourierExact localFourierConcentration
  tameLocalFourierConstantExtension localFourierTameCharacter traitSpecializationTriangleExists
  localFourierBaseLineTensor` (module `Langlands.Correspondence.Laumon.LocalTameFourierAssembly`);
* `LocalFourierZeroInfinityGlobalRankSwanStatement` is
  `localFourierZeroInfinityGlobalRankSwanReduction` (module
  `Langlands.Correspondence.Laumon.LocalFourierGlobalRankSwanReduction`) applied to
  `fourierZeroExtensionRanks` and `fourierLocalRank`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Rank and Swan conductor of `F^(0,∞')`** (Laumon (1987), (2.4.3)(i) b), (2.5.5)): for every
origin monodromy of rank `r` and Swan conductor `s`, the local Fourier stalk realizes a continuous
finite-model representation of rank `r + s` and Swan conductor `s`, both Swan conductors computed
after restriction along the completion homomorphism
(`LocalFourierZeroInfinityRankSwanStatement`); from `localFourierZeroInfinityRankSwanReduction`
and the proofs of its two premises. -/
theorem localFourierZeroInfinityRankSwan : LocalFourierZeroInfinityRankSwanStatement.{u} :=
  localFourierZeroInfinityRankSwanReduction
    (localFourierZeroInfinityGlobalMonodromyReduction fourierInfinityStationaryPhase
      infiniteFourierTargetMonodromy infiniteFourierGmSingularPoints
      localFourierZeroInfinityGlobalStalk
      (localFourierInfinityInfinityGlobalVanishingReduction
        localFourierChartComparison_proof
        (localFourierTameVanishingAssembly localFourierExact localFourierConcentration
          tameLocalFourierConstantExtension localFourierTameCharacter
          traitSpecializationTriangleExists localFourierBaseLineTensor)))
    (localFourierZeroInfinityGlobalRankSwanReduction fourierZeroExtensionRanks fourierLocalRank)

end Langlands.Henniart.Laumon
