# Local tests in the signature charts

`signatureDivisionTests` and `signatureUnitaryTests` extend arbitrary finite
local functions by the twisted tests at the infinite places of the CM field
and by the cohomological unitary test at the unique infinite place of the
rationals. The first construction uses a CM section to index the infinite
places by the real embeddings of the totally real field.

For connected reductive groups, the archimedean factors satisfy
`IsArchimedeanTestAt`. With the exceptional places `divisionTestPlaces E F t`,
`signatureDivisionTests_elliptic` proves the distinguished ellipticity
condition. `signatureDivisionTests_associated` proves association at all real
places for right-invariant division Haar measures. For right-invariant Haar
measures on both sides, `signatureTests_matching` proves matching at rational
infinity after regrouping the division tests over the rationals. These results
impose no matching or regularity conditions at finite places and make no
assertion of finite-place matching.

## Origin and proof

Reindex by `signaturePlaces` from `HarrisClozelRealCoordinates`. Precomposition
by the inverse signature chart recovers `twistedTest`. This gives the
archimedean criterion by `HarrisClozelArchimedeanRegularity` and identifies
the distinguished factor with the twisted function of the noncompact pair.
At each embedding, `associated_factor` supplies a witness for association in
the prescribed chart. Finally the chart identity in the regrouped product
reduces matching to `isMatchingAt_archimedeanTests` from
`HarrisClozelArchimedeanMatching`.
