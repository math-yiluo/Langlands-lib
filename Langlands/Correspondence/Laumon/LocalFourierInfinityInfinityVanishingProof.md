# The phases `(∞,∞')` and `(∞',∞)` vanish on slopes at most one

The module `Langlands.Correspondence.Laumon.LocalFourierInfinityInfinityVanishingProof` proves
`LocalFourierInfinityInfinityVanishingStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierSlopeVanishing`) as
`localFourierInfinityInfinityVanishing`, at the universe `u` of the finite field. The statement
is Laumon (1987), (2.5.4), printed p. 167: the local Fourier transforms of the phases `(∞,∞')`
and `(∞',∞)` kill the lisse inputs all of whose slopes are at most one. Its Markdown page
explains the formulation.

## Proof

The theorem is the implication `localFourierInfinityInfinityVanishingReduction`
(`Langlands.Correspondence.Laumon.LocalFourierInfinityInfinityVanishingReduction`, proving
`LocalFourierInfinityInfinityVanishingReductionStatement`) applied to proofs of its four
premises:

1. `fourierLocalRank` (`Langlands.Correspondence.Laumon.FourierLocalRankProof`):
   `FourierLocalRankStatement`, the conductor formulas for the transform (Laumon, Proposition
   (2.3.1.1));
2. `fourierInfinityStationaryPhase` (`Langlands.Correspondence.Laumon.StationaryPhaseProof`):
   `FourierInfinityStationaryPhaseStatement`, the stationary phase at infinity (Laumon (2.3.3.1));
3. `localFourierInfinityFactors_of_chartComparison localFourierChartComparison_proof`:
   `LocalFourierInfinityFactorsStatement`, the two module comparisons of the local chart step of
   (2.5.4), from the implication `localFourierInfinityFactors_of_chartComparison`
   (`Langlands.Correspondence.Laumon.LocalFourierInfinityFactors`, proving
   `LocalFourierInfinityFactorsFromChartStatement`) applied to `localFourierChartComparison_proof`
   (`Langlands.Correspondence.Laumon.LocalFourierChartComparisonProof`, Laumon's Lemme (2.4.2.1));
4. a proof of `LocalFourierTameVanishingStatement` (Laumon (2.5.3)), given by the term
   `localFourierTameVanishingAssembly localFourierExact localFourierConcentration
   tameLocalFourierConstantExtension localFourierTameCharacter traitSpecializationTriangleExists
   localFourierBaseLineTensor`, the implication of
   `Langlands.Correspondence.Laumon.LocalTameFourierAssembly` applied to the proofs of its six
   premises. The module declares no theorem
   of `LocalFourierTameVanishingStatement`.

The tame vanishing term uses the six premises of `LocalTameFourierAssembly`. The chart comparison is `localFourierChartComparison_proof` in `LocalFourierChartComparisonProof`.

`#print axioms localFourierInfinityInfinityVanishing` reports `propext`, `Classical.choice` and
`Quot.sound`.
