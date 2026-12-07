# Middle-degree Matsushima occurrence from the natural comparison

The compact component atlas in the division-algebra case gives invariant
complements for the fixed-level automorphic forms of every positive scalar
character. The rank alternative gives positivity of the real multipliers.
The uniformization index is nonempty, so the diagonal into the Betti
component product is injective after base change to the complex numbers.
These supply the invariant-complement and comparison inputs of
`cmHarrisMiddleDegreeOccurs_of_automorphicComparison`. With
`CMHarrisComplexUniformizationStatement` and
`CMHarrisLambdaBettiNaturalityStatement` for each coefficient representation,
this proves `CMHarrisMatsushimaOccurrenceStatement`. The proof uses
the transporter-natural isomorphism to transfer the fixed-vector condition
and to descend and extend the nonzero Hecke map across coefficient fields.

## Main declarations

- `cmHarrisMatsushimaOccurrence_of_uniformization_and_naturality hu hnat`: the
  occurrence statement from `CMHarrisComplexUniformizationStatement` and, for every
  coefficient representation, `CMHarrisLambdaBettiNaturalityStatement`, by the argument
  above.
- `cmHarrisMatsushimaOccurrence_of_uniformization_and_higherDirectImage hu hacyclic`:
  the occurrence statement from `CMHarrisComplexUniformizationStatement` and
  `Langlands.Cohomology.ArtinComparison.ArtinComparisonHigherDirectImageStatement`,
  the vanishing of higher classical direct images of analytified finite locally
  constant étale sheaves on smooth quasi-compact complex schemes (SGA 4, Tome 3,
  Exposé XI, Théorème 4.4(ii), printed p. 74). The naturality input is
  `cmHarrisLambdaBettiNaturality_of_higherDirectImage` (module
  `Langlands.Shimura.PEL.HarrisCMLambdaBettiNaturalityOfHigherDirectImage`).

This file proves neither hypothesis; both are hypotheses of the two theorems.
