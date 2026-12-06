# Norm-one comparison for the Harris archimedean pair

The matrix charts transport the inclusion and projection of the multiplier-one
pair to the actual Harris archimedean pair. The construction follows
`SimilitudeNormOneRelativeCohomology` and allows independent universes for the
fields, the algebra and the coefficient space. The complex Lie chart defines
`harrisSplitScalarLieGenerator` as the pullback of the matrix element with
multiplier coordinate \(2\) and identity matrix at each real place.

The isomorphism `harrisNormOneRelativeCohomologyEquiv` uses restriction on
relative cochains. It assumes trivial action of the positive split scalar group
and zero action of its Lie generator. The proof factors each stabilizer element
as its included compact projection times a positive scalar. Each Lie element
differs from its included projection by a multiple of the generator, which
belongs to the stabilizer Lie subalgebra. These identities give compatibility
of the coefficient actions and the inverse maps on cohomology through
`cohomologyEquivOfSplitProjection`.

The inclusion and the compact Lie subalgebra membership criterion come from `HarrisKottwitzNormOneGK`.
