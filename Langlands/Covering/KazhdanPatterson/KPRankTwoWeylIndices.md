# Weyl indices on a relative spectral line

`minimal_weyl_target` applies `exists_relativeWeyl_of_isWeylConjugation` to a conjugation from the minimal standard parabolic. The inverse Weyl element sends every simple root of the target Levi into the empty set, so its standard index equals the source index.

For a relative line with a nonidentity self parameter, `exists_signIndex` matches any exhaustive list of distinct self parameters to the two signs. It matches the complex maps using `lineWeylEnumeration` and recovers their real actions by `realWeylParameter_eq_of_weylParameter_eq`. Different lists on the two sides of a pairing can be matched independently.

`signed_frequency` evaluates the sum of the first transformed imaginary parameter and the second transformed conjugate parameter against a dual vector normalized by the line chart. Conjugating negates the second imaginary parameter. In scalar coordinates the result is `signedDenom`, namely $i(\epsilon x-\epsilon' y)$, where `false` denotes the positive sign.

`weylEstimate_of_sum` gives a finite sum reduction for the shape of the main term in `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. It assumes the unique target, the two index equivalences, the denominator identity, and the corresponding exponent identity at truncation distance $R$. Off $x=\pm y$ every denominator is nonzero. After restricting to the unique target and reindexing both sums, the equal signs give `weylQuotient` at $x-y$ and the opposite signs give it at $x+y$. The scalar prefactor at the target multiplies all four coefficients. This reduction preserves the error bound.
