# Exchange on the support filtration of a proper cut

Let the total rank be positive and let the columns be paired under the pinned twist for a continuous field involution. Place the nonfixed pairs from the outside in, with distinct fixed cuspidal labels in the middle. Suppose the given operator intertwines that twist and fixes a nonzero equivariant functional, as in Whittaker normalization. Then `properExchange_of_outsideIn` gives `ProperExchange`. For each nonempty stable cut there is a support order for which the Jacquet operator exchanges the support quotients according to the partner map. Computing its action on the fixed pieces is a separate comparison in [ProperPlacements](ProperPlacements.md).

## Matching one row

Consider two whole cells at positions $i,j$ in the chosen support order. For each target row $k$, test the first grade on the group of row $k$ and the second on the group of the opposite row, via the pinned isomorphism. [ReflectedSlot](ReflectedSlot.md) shows that the Jacquet operator intertwines these tests. If the two restrictions have no common irreducible subquotient, [OverlapConstituents](OverlapConstituents.md) gives vanishing of the overlap.

For two refinements of a symmetric shape, `CommonRowFactor` means that a smooth irreducible occurs as a subquotient both of the first row induction at $k$ and of the second induction at the opposite row pulled back by the pinned isomorphism. The tensor decompositions of [WholeRowTensor](WholeRowTensor.md) and single-coordinate extraction of [RowRestriction](RowRestriction.md) give this condition from any common irreducible subquotient of the restrictions above.

In `content_eq_of_common_factor`, the two cuspidal multisets agree because each computes the support of this same irreducible. Pullback reverses the order and replaces each column by its partner. Summing the singleton multisets removes the reversal while retaining all multiplicities. Thus `row_comparison` gives the asserted row identities whenever overlap does not vanish.

## Recovering the partner

With at most one fixed column the direct reversal formula applies. Otherwise [CentralGrouping](CentralGrouping.md) controls evaluation on the coarse flag space. This forces alignment of all paired columns in any nonvanishing overlap. The row identities then recover each fixed column using distinctness, as in [AlignedRows](AlignedRows.md). Whittaker normalization supplies the involutivity needed to pass to exchange of the paired quotients. This is the support-filtration step in the internal geometric comparison for AGIKMS §4.3.
