# One- and two-segment genuine products

`KPMultisegmentOrdering.ofListOfDegree` gives a list of genuine cuspidal segments
the type of an enumeration at a specified rank when the degrees sum to that rank.
`KPMultisegmentOrdering.singleton` is the enumeration of a single segment at
its degree.

For the Hilbert cocycle family, `IsProductOf.exists_pairTensor_hilbertFamily`
transports a product along an enumeration with list \([A,B]\) to normalized
induction along `BlockShape.ofPair` of the degrees of \(A\) and \(B\). The list
identifies each factor's segment, and coherence of the choice of segment
representations transports the corresponding factor predicate. The map
comparison for the two-block shape yields the new metaplectic tensor product and
the isomorphism of normalized inductions.

`isCompatible_of_scalarProduct_eq_hilbertFamily` uses the small-centre scalar
criterion to transport compatibility between enumerations of the same rank
with equal scalar products. For a character compatible with a singleton
enumeration, `exists_singletonSocle_hilbertFamily` rewrites the criterion as
the tensor-product character condition on the cuspidal factors of the segment.
It constructs the two tensors needed by `KPSegmentSocleHeadStatement` and
uses the one-block product property to realize the resulting socle as a
singleton product.

These are derived forms of the metaplectic tensor-product and one-block
induction results for applying Kaplan–Lapid–Zou, Proposition 7.4, to the products
in Theorem 7.5. [Kaplan–Lapid–Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, §§4–7](https://doi.org/10.1090/ert/659)
