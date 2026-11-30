# Quotient edge for every adjacent supercuspidal pair

`EdgeQuotientData` records a quotient map for each adjacent position of
a uniform supercuspidal product and a filtration of the quotient's
normalized Jacquet module along the original uniform shape.
`edgeQuotientData` constructs it when the isomorphism classes of each
adjacent pair differ by one determinant twist, in either direction.

The two-block structure theorem supplies a nonzero proper invariant
subspace of the merged slot product. Replacing that slot by its quotient
gives the family \(Y\) on the merged shape. The published `edgeQuotientMap`
gives a surjective intertwiner from the original product to normalized
induction of \(Y\). The lemmas of `SegmentEdgeFactorHypotheses`
give the two inputs to `segmentEdgeJacquetFiltration`.

- `FamilyJacquetVanishing` expresses vanishing along each proper
  slot shape different from the designated refinement. The proof applies
  slot vanishing to the merged quotient and to each unchanged slot via
  its identity quotient.
- `FamilyJacquetEquiv` identifies the Jacquet module along the designated
  refinement with the tensor of the factors obtained by exchanging the
  adjacent pair. The merged slot contributes the reversed pair and every
  unmerged slot contributes its original factor.

Applying `segmentEdgeJacquetFiltration` supplies actual graded equivalences
to transports of the exchanged tensor. The indices are the permutations
conjugating the uniform Levi to itself, minimal for both the uniform pair
and the pair with the source blocks merged. In block coordinates the latter
minimality condition is that the images of the two adjacent source blocks
are in increasing order.
