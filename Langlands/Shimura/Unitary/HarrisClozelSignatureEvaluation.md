# The transferred splitting in signature coordinates

For a central simple unitary datum of positive degree over a totally complex
quadratic extension `F/E` of a totally real field, take signature charts `C`
indexed by a CM section `Φ`. The continuous group isomorphism
`signatureInfiniteProduct` presents the infinite adelic division group as a
product of complex general linear groups indexed by the real embeddings of `E`.
`signatureInclusion` includes a single factor of that product.

For any infinite adelic splitting `s`, `divisionInfiniteInclusion_signature`
identifies the transferred inclusion at the oriented place of `Φ τ` with
`signatureInclusion` at `τ` followed by the inclusion into the full adelic group,
up to conjugating the input by a fixed element of the complex group at `τ`.

## Origin and proof

The product chart combines `InfiniteAdelicGroupPoints.completions`, the
bijection `signaturePlaces` and `signaturePlaceChart` at each embedding.
Naturality of `FiniteAlgebraUnits.affinePointsEquiv` identifies the tensor
coordinate at an embedding with the scalar change along `complexEvaluation`.
Applying `exists_conj_specializedSplitting` to the complex chart from
`FiniteUnitary.matrixChartOfCenterCompatible` proves
`signatureInfiniteProduct_conj` for every infinite adelic point. On a single
oriented factor, `complexEvaluation_coordinate` recovers the original matrix.
Injectivity of `signaturePlaces` allows `complexEvaluation_coordinate_ne` to
be used at every other embedding, where conjugation fixes the identity.
