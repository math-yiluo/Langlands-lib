# Unitary flag classification and normalized comparison

For either parity over a quadratic extension of p-adic fields,
`QuasiSplitUnitary.parabolic_iff` identifies the rational parabolic point
images with conjugates of the matrix stabilizers of isotropic flags.
`maximal_iff` identifies the maximal proper members with conjugates of the
single-cut stabilizers. In rank zero `rank_zero` gives equality with the
whole group for every member, covering both the empty matrix and the
unitary line.

The intersection of the single-cut stabilizers for `c.indices` imposes
exactly the flag equalities for the ends of `c` by `singleLevi_flag` and
`forall_ends_iff`. Transporting the classification of `StandardFlags` along
this equality proves both characterizations. In rank zero there is no
index to test.

`singleData` specializes `StandardFlags.rationalData` to the specified
single-cut Levi of `UnitaryRationalParabolics`. Thus `singleComparison`
uses the original product coordinates over the quadratic extension.
`normalizedComparison` also gives the comparison at arbitrary maximal
members and the rational series coverage for irreducibles. These two
specializations use `ClassicalNormalizedComparison`, which includes the
normalized Jacquet and induction isomorphisms in the point and standard
coordinates, with modulus, sign and occurrence comparisons.
