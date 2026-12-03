# Degrees of genuine cuspidal segments

The degree of a genuine cuspidal segment multiplies its length by the rank of
its cuspidal base. Proposition 7.4 of Kaplan, Lapid and Zou uses the union and
intersection of the supports of aligned segments. The module derives the
corresponding degree identities for the presentations in `KPSegmentRelations`.

`KPCuspidalSegment.supportEquiv` sends a position to the isomorphism class of
its member, tagged with the rank. Every support member is in the image by
definition. To prove injectivity, lift the scalar uniformizer of the base
general linear group to the cover. Its commutators lie in the central kernel
and have \(n\)-th power one, so the \(n\)-th power of the lift is central.
The determinant norm of its projection is positive and differs from one
since the rank and \(n\) are positive. This central element acts on the
irreducible base by a nonzero scalar. An equivalence between two twists
therefore forces the two real powers of the determinant norm to agree.
Injectivity in the real exponent and positivity of the step give equality of
the positions. Taking cardinalities of this equivalence proves `support_ncard`.

An inclusion of supports identifies the ranks by comparing the rank tag of
the member at the first position of the smaller support. Thus equality of
supports preserves degree, and `IsWeaklyEquivalent.degree_eq` applies this
fact to the common-interval presentations in the definition of weak
equivalence. In `degree_inter_add_degree_union`, support inclusions identify
the rank of each of the segments with that of the union. Finite set
inclusion–exclusion then adds the intersection and union lengths. In
`degree_union_of_inter_eq_empty`, the intersection has cardinality zero, so
the union has the full product degree.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087.
See §4.1, (4.3b), p. 1062 (PDF p. 22), for central lifts and §7.1,
Definition 7.1, Definition 7.3 and Proposition 7.4, pp. 1082–1083
(PDF pp. 42–43), for the degree, weak equivalence and aligned supports.
The retained source is `kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
