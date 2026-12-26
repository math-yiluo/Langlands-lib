# Canonical rank subrepresentations for an index-two extension

The terminal degree in AGIKMS, Appendix B, §§B.2–B.5 depends on the
cardinality of the simple roots in the cuspidal support. This module
constructs the corresponding rank subspaces from the rational support
decomposition and the action of the other component. It imposes no
finite-length condition.

For a representation of the subgroup in rational coordinates,
`rankSpace E t A` is the intersection of the kernels of all intertwiners
to representations of pure rank different from `t`. A morphism between
objects of different pure ranks vanishes. Indeed a common irreducible
subquotient would give two associated cuspidal supports with different
cardinalities, contradicting `series_card_eq`. Thus every image of an
object of rank `t` lies in `rankSpace E t A`.

The rational support block projections followed by their inclusions sum
to the identity. Pulling their images back from the chart proves
`rankSpace_spans` with ranks from zero to the cardinality of the full
root basis. Conversely, on a subobject contained in the rank subspace the
projections of that rank are jointly injective, since all remaining
projections vanish there. Every irreducible subquotient therefore occurs
in a block of the specified rank. This proves `rank_of_range_le`.

For matching terminal data, `Matches.rankPart` equips the rank subspace
of the restriction with the full group action. Stability under the
subgroup follows from equivariance of all the test maps. For the other
component, precompose a conjugated test map with the action of the
chosen representative. `Matches.conjugate_rank` preserves its target
rank, so this composite also kills the original vector.
`Matches.rankPart_rank` applies the subobject criterion to this inclusion.
