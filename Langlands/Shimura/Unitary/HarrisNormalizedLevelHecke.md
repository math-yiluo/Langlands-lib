# Double-coset operators on the normalized adelic level

For sections with values in a vector space \(V\),
`normalizedLevelHecke U g` sums the values at the finite right classes
\(ykgU\) as \(k\) runs through \(U/(U\cap gUg^{-1})\). Here \(y\) represents
the finite coordinate of the input, and the real coordinate stays fixed.
The operator uses the coset index and the finite-level convention of
`LevelHecke.heckeOperator`. Changing \(y\) by a right factor in \(U\)
permutes the summands, which defines the operator on right classes.

If the rational linear transport on the fibers depends only on the real
coordinate, `normalizedLevelHeckeHom` upgrades the sum to a map of
rational group representations. Left multiplication on the finite
coordinate commutes with the right coset sum. The linear transport on
the real coordinate distributes over the sum. A pointwise linear map
depending only on the real coordinate commutes with this operator by
the same distributivity.

In particular, for sections with values in a single representation
\(P\), the operator gives `normalizedLevelCohomologyHecke` on the
cohomology of the section representation. The pointwise unit of scalar
extension commutes with the finite sum by additivity, so naturality of
the scalar comparison gives
`normalizedLevelCohomologyHecke_scalarComparison`. For a division datum
and a characteristic-zero coefficient field, the bijectivity proved in
`HarrisNormalizedLevelCohomology` identifies the operators over the
extended field with the scalar extensions of the original operators.
