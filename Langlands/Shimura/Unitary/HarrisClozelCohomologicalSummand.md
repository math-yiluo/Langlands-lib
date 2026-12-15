# Cohomology in a detected unitary summand

`signatureInfiniteHaar` pushes the product of the distinguished and compact
Haar measures to the infinite adelic unitary group along the inverse Harris
signature chart. A continuous group isomorphism preserves the Haar property.
Since the rational field has a single infinite place, the infinite part of
`signatureUnitaryTests` pulls back to the real unitary test of the given
`HarrisClozelArchimedeanTests`.

For an untwisted trace-class spectrum test, `SpectrumTest.exists_chartTrace`
transfers a nonzero summand coefficient to a nonzero trace of the infinite
factor in any compatible continuous group chart. The measure must be the
pushforward of the chart measure, and the functions must agree under pullback.
The proof uses `infiniteOperator_traceClass` and `infiniteTrace_ne_zero` from
`HarrisClozelInfiniteCoefficient`. Change of variables for the vector-valued
integral identifies the same operator in the two charts.

`exists_cohomology_of_signatureCoefficient` applies this result to a division
datum of degree greater than one with an irreducible coefficient Lie action.
For the given signature tests and Haar measures, a nonzero coefficient in a
trace-class test with identity twist gives an irreducible Harish-Chandra
module with nontrivial tensor cohomology in some degree for that coefficient
system. Its embedding lies in the same adelic summand indexed by the nonzero
coefficient.

## Origin

The construction combines the infinite trace criterion above with
`exists_harrisUnitaryArchimedeanCohomology_of_hasTrace` from
`HarrisClozelArchimedeanOccurrence`. The isometry of `embedding_σ` has nonzero
domain by irreducibility. Its intertwining and image properties provide the
embedding hypotheses of the real-place result.
