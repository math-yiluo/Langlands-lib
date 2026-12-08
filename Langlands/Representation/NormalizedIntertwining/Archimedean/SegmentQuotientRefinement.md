# The reversed segment data as a refinement

In the segment construction of Mœglin–Waldspurger (1989), §I.8, printed
pp. 633–634, the fine inducing data consist of consecutive copies of
the discrete series block for each segment. The segment reversal
permutes these copies within each segment. Section I.10, printed p. 639,
then permits permuting whole segments together.

`reversedSegmentShape_eq` identifies the fine shape after the restoration
and reversal with the flattening of `segmentRefinement`. The initial
permutation cancels its inverse, and reversal preserves all the ranks in
each segment. `reversedSegmentBlocks_heq` identifies the fine block family
with `segmentBlocks`. At a position belonging to segment \(i\), the
restored and reversed position still belongs to \(i\), so both blocks
are \(\pi_i\). Applying this identity at the inverse index of a subsequent
permutation identifies the permuted families in
`permuted_reversedSegmentBlocks_heq`.
