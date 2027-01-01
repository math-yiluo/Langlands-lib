# Local choices and the joint infinite orbital sum

The unstable product argument for Corollary 5.2(b) in Arthur, *A stable
trace formula III*, §5, pp. 72–73, motivates varying a finite factor of a
test with a stable nullity condition. The following regular orbital
calculation isolates this factor while allowing a joint test on all
infinite places. It uses the Haar comparison of `UnipotentHaarPlaces`
and the local stable projections of `StableProjectionSpace`.

A `ProjectionLifts` system chooses one measured ordinary representative
in each orbit of each local stable projection. For a fixed projection
these representatives must be geometrically conjugate before passage to
the central quotient. `exists_of_covers` obtains the system from coverage
of regular points and a regular normalization. For each local projection
choose a global regular stable class giving it, apply
`FactorChoice.coherent_exists` to the lifts of that class and retain the
indices at the specified place. `choice` uses this same local selection
in every class with that projection.

For a joint test and a tuple of local projections, `value` is the product
of the finite local orbital sums times `infiniteValue`. The latter sums
one joint orbital integral for each tuple of ordinary factors at infinity.
For projections of a single global class this sum includes precisely the
infinite patterns used by `JointTest.integrals`. Indeed, `allInfinite`
uses `RegularOrbit.admissible` when all infinite places are present. A
finite tuple from any orbit of the class can be combined with the given
infinite tuple. The projection from patterns to infinite tuples is then
bijective. Reindexing the sum after `Factors.sum_product` gives `sum_eq`.

`split_value` extracts the local sum at one finite place. The remaining
factor `complementary` is unchanged if the projection and finite test at
that place change and all other data agree. This follows by equality of
the factors in the product with that place removed and equality of the
joint infinite integrals.

Finally `regular_value` specializes to measured places from a Haar family
with unitary character, using `HaarFamily.regular_sum`. If the family
agrees on the lifts of the regular normalization, the value on the
projections of a global stable class equals a nonzero scalar times its
basis sum on the height restriction. The scalar is common to all joint
tests whose restrictions belong to the specified geometric test space.
This result presumes a full test with the indicated joint factorization.
