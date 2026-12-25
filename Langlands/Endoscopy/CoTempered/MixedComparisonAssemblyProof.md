# Proof of the mixed comparison assembly

Module `Langlands.Endoscopy.CoTempered.MixedComparisonAssemblyProof`.

This module proves `MixedComparisonAssemblyStatement` (module `MixedComparisonAssembly`),
AGIKMS Lemma 4.4.4 for an ordered pair `(y, x)` with `x` the Aubert dual of `y` (Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3), as the theorem
`mixedComparisonAssembly`.

## Declarations

- `mixedComparisonAssembly : MixedComparisonAssemblyStatement`.

## Proof

The theorem is `MixedComparisonAssembly.of_components` (module
`MixedComparisonAssemblyReduction`), which derives the assembly from the two component
statements, applied to their proofs:

- `mixedComparison : MixedComparisonStatement` (module `MixedComparisonProof`), Lemma 4.4.4
  (2) evaluated on matching pairs together with the twist comparison;
- `mixedFactorComparison : MixedFactorComparisonStatement` (module
  `MixedFactorComparisonProof`), Lemma 4.4.4 (1) for one ordered pair of sides.
