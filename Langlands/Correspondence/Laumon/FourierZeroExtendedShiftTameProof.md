# Tameness of the first transform at infinity

The module `Langlands.Correspondence.Laumon.FourierZeroExtendedShiftTameProof` proves
`FourierZeroExtendedShiftTameStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformReduction`) as
`fourierZeroExtendedShiftTame`, at the universe `u` of the finite field. The statement is Laumon
(1987), (2.5.5), printed pp. 168–169: for a nontrivial `ψ` and a lisse sheaf `F` on `𝔾_m`, tame
at the origin, whose restriction to `η_∞'` has all slopes `< 1`, the restriction
`𝓗⁻¹(𝓕ψ(j_!F[1]))|η_∞` is tame.

## Proof

The theorem is the implication `fourierZeroExtendedShiftTameReduction`
(`Langlands.Correspondence.Laumon.FourierZeroExtendedShiftTameReduction`, proving
`FourierZeroExtendedShiftTameReductionStatement`) applied to proofs of its six premises:

1. `infiniteFourierTargetMonodromy` (`Langlands.Correspondence.Laumon.InfiniteFourierTargetMonodromy`):
   `InfiniteFourierTargetMonodromyStatement`, the generic monodromy of the transform at `∞'` is
   its nearby stalk (SGA 7 XIII (2.1.4); Laumon (2.3.3.1));
2. `infiniteFourierGmSingularPoints` (`Langlands.Correspondence.Laumon.InfiniteFourierGmSingularPointsProof`):
   `InfiniteFourierGmSingularPointsStatement`;
3. `localFourierZeroInfinityGlobalStalk`
   (`Langlands.Correspondence.Laumon.LocalFourierZeroInfinityGlobalStalkProof`):
   `LocalFourierZeroInfinityGlobalStalkStatement`, the stalk at `(0, ∞')` of the global vanishing
   cycles of `j_!F[1]` is `F^(0,∞')(V)` (Laumon, Lemme (2.4.2.1)(i));
4. `localFourierChartComparison_proof` (`Langlands.Correspondence.Laumon.LocalFourierChartComparisonProof`):
   `LocalFourierChartComparisonStatement`;
5. a proof of `LocalFourierTameVanishingStatement` (Laumon (2.5.3)), given by the term
   `localFourierTameVanishingAssembly localFourierExact localFourierConcentration
   tameLocalFourierConstantExtension localFourierTameCharacter traitSpecializationTriangleExists
   localFourierBaseLineTensor` (see `LocalTameFourierAssembly.md`); the module declares no
   theorem of `LocalFourierTameVanishingStatement`;
6. `localFourierInfinityInfinityVanishing`
   (`Langlands.Correspondence.Laumon.LocalFourierInfinityInfinityVanishingProof`):
   `LocalFourierInfinityInfinityVanishingStatement`, Laumon (2.5.4).

`#print axioms fourierZeroExtendedShiftTame` reports `propext`, `Classical.choice` and
`Quot.sound`.
