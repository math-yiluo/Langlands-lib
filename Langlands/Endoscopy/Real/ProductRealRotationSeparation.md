# Separation of spectral weights by strongly regular rotations

Fix a real reductive group $R$ satisfying `R.IsConnectedRealPoints`, a compact Cartan $H$ (`R.IsCompactCartan`), and a frame $F$ with linearly independent forms. The frame map $H\to T$ to the coordinate torus is a continuous surjective homomorphism. Compactness of $H$ lets us apply the open mapping theorem to this map. Projection from the rho cover to $H$ is also open.

## Density on the cover

A `StrongRotation` has nonvanishing type D denominator and at most one self-inverse coordinate. The dense locus `Regular` in the coordinate torus satisfies both conditions. The identity placement gives the denominator condition, and the square of each coordinate differs from one. Pulling this larger dense locus of strong rotations back through both open maps gives `dense_strongRotation_cover`.

## Character sums

Assume also `PreconnectedSpace` on $H$, a positive system $P$, a Haar measure on the norm-one group, and a real sum with `Discrete` data matching the orthogonal section by `MatchesOrthogonal`. Give each [oriented class](ProductRealClasses.md) a complex weight. The [weighted character](ProductRealWeighted.md) on the points of $H$ with strong rotation coordinates determines all the weights.

Indeed, on the preimage of these points in the rho cover, the criterion `regular_iff_denominator` gives regularity. Multiplication by the Weyl denominator there turns an equality of two character sums into an equality of finite Fourier sums (`weightedNumerator_spec`). These Fourier sums are continuous on the entire cover, so density extends their equality everywhere. Cancelling the denominator on the regular set gives the hypothesis of `weightedCharacter_eq_iff`, which recovers the coefficients using the disjoint class supports. This argument requires no extension of the character values across singularities.

## Recovering the weights

Fix the degree equality $s.\mathrm{NO}=2(m+1)$ and a complex chart over a marked plane chart. `familyTransform` records the [Galois-weighted transforms](ProductRealRotationCharacterTransform.md) for every strongly regular coordinate list and every section over its rational classes. To prove injectivity, take any Cartan point with such coordinates and use `RotationSection.exists_base` to make it the representative of the identity class. Finite inversion on this section recovers the weighted character at the prescribed point. The preceding separation argument applies.

For an exponent satisfying `OrientedSpectrum`, `familyTransform_eq_alternant_iff` shows that all these transforms equal the sum of the allowed sign characters times the signed parity alternant divided by the type D denominator precisely when every spectral weight is one. The forward implication uses injectivity and the unit-weight formula `RotationSection.transform_one`. The reverse implication evaluates that formula directly. This characterizes weights within the specified oriented family and assumes no identification of that family with a Langlands packet.
