# Proper parabolics and positive placements

In the calculation of AGIKMS §4.3, pp. 84–87, a whole fixed cell determines
a placement of the column pairs into the row pairs and the middle row.
`PairSizes.positive_of_nonempty` observes that the number of outside row
pairs must be positive at a nonempty cut. With no outside row pairs the
cut set produced by the placement is empty.

`Columns.ProperExchange` asks for support exchange for some support order
at every nonempty stable cut. `Columns.PlacementComparisons` asks for the
fixed comparison on the domains obtained from exchange, at cuts arising
from placements with at least one occupied outside row pair. The number of
such row pairs is bounded by the number of column pairs. The condition
quantifies over all orders and exchange witnesses at these cuts.

`fixed_of_placements` uses the fixed-cell bijection `ColumnOrbits.fixedStandard`.
If the cut admits no placement, any whole fixed cell would give one, so the
comparison is vacuous. Otherwise a positive placement gives the required
comparison directly. `weylData_of_placements` combines it with exchange and
the flag at the empty cut.

For paired data with at most one fixed column, `properExchange_of_paired`
obtains exchange from the pinned action and a fixed nonzero Whittaker
functional. With no column pairs there is no positive placement. This gives
`weylData_single_column` for the single fixed column in positive rank.
