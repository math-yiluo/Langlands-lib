# The common multiplier Satake identity in relative coordinates

`relative_weighted` gives `WeightedIdentity` for a Kottwitz spherical base change homomorphism in arbitrary unramified degree. It translates the cocharacter convention of the chart into the relative Satake transforms used for stable base change in the setting of Clozel (1990, §6.1).

For one factor, `imageWeight` extends the normalized diagonal weight to the upper group by zero outside the image of the base torus. Injectivity of base change recovers the original diagonal weight. At the ordered norm of an upper torus point it recovers the upper weight for the pulled back character, by `diagonalWeight_norm`. Multiplication on the right by a unipotent radical element leaves the corresponding Iwasawa weight at this diagonal value.

The geometric evaluations of the matrix coefficients jointly detect zero and one. They therefore detect diagonal matrices and upper unipotent matrices. The base point has the same geometric coordinates after scalar extension, so the same test works there by injectivity of coefficient extension.

The proof evaluates the coefficient pushforward of `KottwitzCocharacterWeights` against the product of the image weights in upper coordinates. For each coset, right invariance permits the use of an Iwasawa representative. `extension_component` identifies the base terms and `norm_component` identifies the upper terms. The two resulting finite sums are precisely the ones in `WeightedIdentity`.
