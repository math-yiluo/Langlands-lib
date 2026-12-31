# Pinned pairing after central grouping

This part of the geometric comparison for AGIKMS §4.3 treats a nonempty list of fixed columns. In positive rank, assume that the columns are paired under the pinned twist for a continuous field involution, that the nonfixed pairs are placed from the outside in and that the twist of the complex is the given pinned twist. Then `coarse_kernel` supplies a symmetric coarser parabolic isolating each nonfixed column. For a section vanishing on this parabolic, its image under the given operator vanishes at the identity.

For a finite list of column indices, `WordOrdered` means that the singleton segments of their cuspidal data, in that order, satisfy `IsPrecedenceOrdered`. This condition allows the comparison of products below.

`Isolates.fixed_of_distinct` shows that if two distinct columns lie in one coarse row of the ordered refinement, each is fixed. Otherwise the isolation property would force the two indices to coincide. Thus an injective list contained in one row satisfies the precedence order. Indeed the columns at any two distinct positions are fixed, so [FixedPrecedence](FixedPrecedence.md) excludes precedence.

The row reflected by the pairing has the same column multiplicities after applying the pairing and reversing the order. `reflected_word_sum` proves the equality for all additive weights by summing over the full column set and changing variables by the involution. `word_related` uses singleton segments as weights and applies independence of ordered products of segment socles.

By [RowProducts](RowProducts.md), the pinned pullback of the opposite row is represented by exactly this reversed list of partner columns. The two lists are injective and both lie in the same row. Consequently `grouped_pairing` identifies the pullback with the desired row induction, with ranks transported by symmetry. Finally `coarse_kernel` chooses the grouping from [GroupedColumns](GroupedColumns.md) and applies the kernel transfer of [GroupedPullback](GroupedPullback.md).
