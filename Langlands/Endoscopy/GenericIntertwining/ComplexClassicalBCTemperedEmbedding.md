# Tempered embedding for the complex split groups of types B and C

`bcTemperedEmbedding` constructs an equivariant linear isometry from each
irreducible unitary tempered Hilbert representation into a normalized
principal series with unitary inducing data. It works for all ranks, including
zero, with the given Borel Haar measure on the zero group.

`bc_connectedSpace` gives inner type by
`RealReductiveGroup.isInnerType_of_connectedSpace`. The complex bilinear Lie
equations give minimality of every cuspidal pair by
`FormLie.isMinimal_of_complex`. The complete flag has a minimal parabolic and a
commutative diagonal Levi. Thus `temperedCharacterEmbedding` applies at this
Borel, giving a character of the zero Levi and an imaginary split functional.

`bcBorel_levi_parameters` restricts the diagonal homomorphism to the Levi.
By `continuous_bcDiag` it is continuous since the coordinates are projections, inverse projections,
or the constant one in the middle. Surjectivity follows from the diagonal
criterion in `SplitBC.torusStatement` since the complete flag Levi has no
off-diagonal entries. The first member of each paired set of coordinates
recovers the corresponding torus coordinate, so the zero Levi character
formula agrees with `bcInducing` there. The split part has real diagonal
entries by `bcBorel_splitPart_im`. Applying `exists_unitary_flag_data`
identifies both inducing parameters with the ones defining `bcPrincipalSeries`
for a single tuple of unitary characters.

`bcTemperedPresentation_of_irreducible` deduces the full presentation under
`BCPrincipalSeriesIrreducibleStatement`. The image of the embedding is closed,
invariant and nonzero, hence the whole irreducible principal series. The
resulting isometric equivalence inherits equivariance from the embedding.
