# Exhaustion by genuine multisegment socles

`KPMultisegmentOrdering.HasLengthOneSegments` says that each segment in
an ordering has one position. Both theorems below concern positive rank
in the Hilbert-pairing Kazhdan–Patterson family of
`KPMultisegmentClassificationStatement`.

`KPMultisegmentOrdering.exists_lengthOneSegments_of_isIrreducible` assumes
`KPProductAssociativityStatement` and `KPOneBlockProductStatement`. For an
irreducible genuine representation with a given scalar central action,
the initial embedding starts from its cuspidal support. Decompose
the inducing representation of the covered Levi into a metaplectic
tensor product of quasicuspidal factors. The induced central character
agrees with that of the embedded irreducible representation.

The positive reducibility exponent of each factor defines a segment
with start zero and length one. Its sole member is isomorphic to the
factor because the determinant twist has exponent zero. After transporting
the tensor to the enumeration shape, replace each factor by a weakly
equivalent socle of its one-position segment. The same Levi representation
is a tensor product of the new factors at the given central character.
Its induction gives the desired embedding in the initial segment product.

`kpZelevinskySocleExhausts_hilbertFamily` takes the same associativity and
one-block statements, together with `KPSegmentSocleHeadStatement`,
`KPIrreducibleProductCommutationStatement`, `KPTwoSegmentProductStatement`,
`KPProductConstituentFactorsStatement`, `KPUnlinkedProductIrreducibilityStatement`,
and `KPProductMultiplicityOneStatement`. It applies the ordering argument
to the initial embedding. The resulting product has an irreducible socle,
so the embedded irreducible representation realizes that socle.
The conclusion `KPRealizationExhausts` for `IsZelevinskySocle` gives a
permitted ordering compatible with the specified character and a product
at that character whose irreducible socle is the given representation.

The argument uses cuspidal support, the genuine metaplectic tensor product,
and the linked-pair exchange for the socle classification. [Kaplan–Lapid–Zou,
Proposition 5.2, Proposition 7.4 and Theorem 7.5](https://doi.org/10.1090/ert/659)
