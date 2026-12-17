# The geometric endpoint with multiplicity for CM fields in universe zero

`harrisEvenGeometricMultiplicityUniverseZero` proves
`HarrisEvenGeometricMultiplicityUniverseZeroStatement.{uV, uW}`, the specialization
of `Langlands.GaloisRepresentation.HarrisEvenGeometricMultiplicityStatement` to
`.{0, uV, uW}`. Only the universe of the CM field is fixed. The Galois
representation and the local factors use independent universes `uV` and `uW`.

The proof applies the [purity assembly](HarrisEvenGeometricMultiplicityPurityAssemblyProof.md)
to three theorems. `FiniteUnitary.harrisEvenOnePlaceDatum` supplies the division
datum and the second real place. `clozelAutomorphicOccurrenceEveryDatum` gives
a cohomological transfer on this datum. Applied to that same transfer,
`harrisCohomologicalTransferGaloisEveryDatum.{uV}` supplies the Galois
representation with positive multiplicity. The assembly lifts the local factors
to `uW` while preserving the Euler polynomial identities in Clozel's normalization.
