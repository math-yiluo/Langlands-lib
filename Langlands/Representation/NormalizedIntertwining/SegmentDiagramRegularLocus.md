# A regular parameter for the last full operator of the segment diagram

In the diagram of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
§I.11, the last full operator moves the blocks of the reversed segment
parameter by a permutation that preserves the order within each segment.
To find a parameter where an operator for such a permutation is
holomorphic, choose real segment centers with sufficiently large gaps.

The results on normalized families in this module take two analytic
statements as premises: `RefinedIntertwiningAtPointStatement` and
`TemperedHolomorphyStatement`. Apart from the final theorem described
below, they also assume irreducible admissible blocks, each isomorphic to
a twisted induction of irreducible, admissible, tempered factors with
real shifts of absolute value less than one half.

`mem_permutationInversions_of_refined` compares the source and target
lexicographic orders of the flattened blocks. An inversion of the lift
must exchange two different outer blocks, and those blocks form an
inversion of the outer permutation.
`isNormalizedHolomorphicAt_of_temperedRefinement` applies the tempered
chamber condition to the refined blocks and transfers holomorphy through
`RefinedIntertwiningAtPointStatement`. A gap of one on a coarse inversion
is enough because the two inner shifts have absolute values less than
one half.

For the internal reversal the two ends of an inversion lie in one
segment. Their real parts differ by at least one for every center.
`isHolomorphicAt_restricted_segmentReversal_of_temperedRefinement`
uses this gap for the refined operators and pulls a regular
presentation back to the space of segment centers.

`exists_segmentParameter_reversal_separated` takes the centers to be a
decreasing arithmetic progression of step \(1+\sum_i k_i\). The
half-widths of the segments bound the two within-segment contributions
on an inversion, leaving a gap of at least one.

`segmentParameter_reindex_affine` expresses every reindexed segment
parameter as the sum of its value at zero and the coordinate of the
corresponding segment. The affine pullback of a presentation regular at
the separated parameter gives `exists_normalizedPresentation_restricted_to_reversedSegments`.

`genericSegmentDiagram_exists_finalPresentation` applies this result to
the last full operator in the diagram, again assuming both analytic
statements. Its blocks are generic, each isomorphic to a twisted
induction of irreducible square-integrable factors with real shifts of
absolute value less than one half. It takes the refinements of the
original blocks to the reversed order, uses square-integrability of each
factor to get temperedness, and cancels the preliminary permutation in
the reversed parameter. The proof first obtains a presentation regular at
the constructed separated center and then concludes the existence
statement.
