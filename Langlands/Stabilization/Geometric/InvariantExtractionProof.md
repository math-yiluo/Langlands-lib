# Reading invariant coefficients from a single test

`invariantExtraction` proves `InvariantExtractionStatement` for the two
ranges in §2 of Arthur, *A stable trace formula I. General expansions*.

## The separating test

Let $E$ have the prescribed support property. The projected set of parts
is locally finite, since the parts meeting a bounded set are an image of
the corresponding finite set of indices. `testMultipliers` supplies
orbital variation from the normalized data. `orbitalSeparation` now gives
a test with value one on the chosen index and zero on the other members
of $E$. This already works in the orbital range.

For an elliptic index, a global point belonging to its orbit gives a
point in the locus of its part. `GlobalPart.weylTuple_image` therefore
makes the image of this locus a singleton given by a diagonal polynomial.
Admissibility of the index makes this polynomial admissible by
`localization` and constancy of the Weyl tuple. Apply this argument
on the whole projection of $E$.

At the chosen finite place the Hecke space has stable cutoffs and the
regular normalization identifies the stable kernel. The cutoff and
kernel implications in `heckeGeometricCriteria` give the hypotheses of
`admissibleReplacement`. Replace the separating test by an admissible
one agreeing with it near all the indicated parts. `localization` makes
the difference evaluate to zero on every member of $E$.

## Recovery and local finiteness

Given two expansions of the same form, take $E$ to be the union of their
supports. It again has the required support property. The separating
test at an index of $E$ reads off its coefficient in either expansion by
`finsum_eq_single`, allowing zero in either one. Outside $E$ both vanish.
This proves equality of the two functions on the entire basis.

On any part with a basis vector there is a test whose support meets the
locus of that part. Otherwise `localization` would make the vector zero.
Discreteness for that test bounds the indices on the part by a finite
set. Parts with empty basis need no bound. `Finsupp.ofSupportFinite`
therefore gives the coordinate family $q$. Its nonzero parts belong to
the projection of the given support. Use the basis expansion in
`localization` on the inverse images of $q$ under the coordinate maps to
obtain the block sum representing the form. Equality of scalar expansions
gives the identification with every expansion and uniqueness of $q$.
