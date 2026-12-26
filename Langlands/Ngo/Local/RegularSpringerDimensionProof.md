# Computing the dimension of the regular affine Springer fibre

`regularSpringerDimension` applies `affineSpringerOrbit` to obtain the
centralizer comparison and a natural isomorphism from its local Picard
functor to the regular Springer orbit. On the same disc it applies
`discPicard_of_factorization` using `cameralPicard`,
`regularCentralizerComparison`, `cameralComparison` and `cameralFactorization`.
The resulting `DiscPicardResult.dimension` gives the Picard presentation,
its dimension, existence of a cameral lift and the equality
$2\delta+c=d$ for each lift.

The auxiliary construction `orbitPresentation` composes the points of each
Picard stage with the orbit isomorphism. Its inverse gives exhaustivity, and
naturality gives the change of algebra identity. The schemes and their
transition maps stay the same, so the new presentation has finite type stages
and the same dimension. `IndSchemePresentation.dim_eq` transfers the
dimension calculation to every other presentation of the regular locus.

Finally `regularInclusion` is injective on every test since the underlying
Grassmannian class is unchanged. Applying
`IndSchemePresentation.dim_le_of_injective` to it gives the lower bound for
the full fibre.
