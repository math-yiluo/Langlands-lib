# Rank and Swan conductor of `F^(0,∞')`

The module `Langlands.Correspondence.Laumon.LocalFourierZeroInfinityRankSwanProof` proves
`LocalFourierZeroInfinityRankSwanStatement` (module `Langlands.Correspondence.Laumon.LocalFourierRankSwan`)
as `localFourierZeroInfinityRankSwan`, at the universe `u` of the finite field. The statement is
Laumon (1987), (2.4.3)(i) b) and (2.5.5), printed pp. 163 and 167–169: for every origin monodromy
of rank `r` and Swan conductor `s`, the local Fourier stalk realizes a continuous finite-model
representation of rank `r + s` and Swan conductor `s`, both Swan conductors computed after
restriction along the completion homomorphism.

## Proof

The theorem is the implication `localFourierZeroInfinityRankSwanReduction`
(`Langlands.Correspondence.Laumon.LocalFourierRankSwanReduction`, proving
`LocalFourierZeroInfinityRankSwanReductionStatement`) applied to proofs of its two premises, each
the application of a further implication:

1. `LocalFourierZeroInfinityGlobalMonodromyStatement` (the generic monodromy of `FTψ(j_!F)` at
   `∞'` is `F^(0,∞')(V)`, Laumon (2.5.5)) is `localFourierZeroInfinityGlobalMonodromyReduction`
   (`Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyReduction`) applied to
   - `fourierInfinityStationaryPhase` (`StationaryPhaseProof`), the stationary phase at infinity;
   - `infiniteFourierTargetMonodromy` (`InfiniteFourierTargetMonodromy`);
   - `infiniteFourierGmSingularPoints` (`InfiniteFourierGmSingularPointsProof`);
   - `localFourierZeroInfinityGlobalStalk` (`LocalFourierZeroInfinityGlobalStalkProof`);
   - a proof of `LocalFourierInfinityInfinityGlobalVanishingStatement` (the stalk at `(∞, ∞')` of
     the global vanishing cycles of `j_!F[1]` vanishes for `F` tame at `∞`), namely
     `localFourierInfinityInfinityGlobalVanishingReduction`
     (`LocalFourierGlobalStalkVanishingReduction`) applied to `localFourierChartComparison_proof`
     (`LocalFourierChartComparisonProof`) and to the tame vanishing term
     `localFourierTameVanishingAssembly localFourierExact localFourierConcentration
     tameLocalFourierConstantExtension localFourierTameCharacter traitSpecializationTriangleExists
     localFourierBaseLineTensor` (see `LocalTameFourierAssembly.md`; the module declares
     no theorem of `LocalFourierTameVanishingStatement`);
2. `LocalFourierZeroInfinityGlobalRankSwanStatement` (rank and Swan conductor of `FTψ(j_!F)` at
   `∞'`) is `localFourierZeroInfinityGlobalRankSwanReduction`
   (`Langlands.Correspondence.Laumon.LocalFourierGlobalRankSwanReduction`) applied to
   `fourierZeroExtensionRanks` (`FourierZeroExtensionRanksProof`, Laumon (2.3.1.3)) and
   `fourierLocalRank` (`FourierLocalRankProof`, Laumon (2.3.1.1)).

The modules named without prefix are modules of `Langlands.Correspondence.Laumon`.

`#print axioms localFourierZeroInfinityRankSwan` reports `propext`, `Classical.choice` and
`Quot.sound`.
