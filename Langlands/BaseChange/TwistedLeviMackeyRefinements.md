# Source refinements of the relative geometric cells

Rogawski's Lemma 8.2 and the proof of Bernstein–Deligne–Kazhdan's
Combinatorial Lemma 3.3 in §5.5 use source intersections to measure the depth
of the geometric terms. The following facts express this comparison for
consecutive block shapes of a general linear group.

`ProperRefinement.further` applies a block refinement to an already proper
source. Flattening adds cuts, so the fine parabolic lies in the source
parabolic and its block count is at least that of the source.
`ProperRefinement.further_eq_or_length_lt` compares the two cut sets.
Equality of cuts determines the shape. Strict inclusion increases the
number of cuts and hence the number of blocks.

`blockMinimalRepresentativeOne` supplies the identity permutation in the
relative Weyl set. Its two block order conditions are strict monotonicity of
the coordinate embeddings. For equal source and target shapes,
`flatten_eq_of_identityIntersection` computes the source Weyl intersection as
the original Weyl subgroup. A block Weyl subgroup determines its shape.
