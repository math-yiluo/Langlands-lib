# Linear segment data for Jacquet transfer

The results in `Langlands.KazhdanPatterson.HeadJacquet` extract the linear
information needed at a maximal standard parabolic. The segment convention is
that of `IsSegmentHead`, the irreducible quotient of the increasing product.
The normalized upper Jacquet functor therefore takes the high end of the
segment first. This is the head case of the linear segment computation in
`DivisibleBlockSegmentJacquetStatement`.

`IsOrderedCut Δ Γ₁ Γ₂` records the resulting order. It requires that
the second segment have the base of `Δ`, the first have that base twisted
by the length of the second, and the two lengths add to the length of `Δ`.
The relation makes sense for any three segments over the same local field
package with the same topological data. The block sizes and the choice of
representatives enter separately in `pair_factors`.

## Support and vanishing

`support_head` uses the quotient map followed by an equivalence to realize the
multiset of segment members as a supercuspidal support. `segment_eq` applies
`glSupercuspidalSupportUniqueness` to two such realizations of one representation,
passes to the underlying sets, and uses `Segment.eq_of_support_eq` with
`cuspidalIntegralTwistFreeness`. Both arguments allow a transport of the rank.

`zero_of_not_dvd` realizes the head as a subquotient of the uniform cuspidal
induction and applies `uniformJacquetVanishing` to any block whose size is
indivisible by the rank of the base. These three lemmas are unconditional.

## Characters and the two factors

The next results assume `AllFieldBZ.SegmentHeadSquareIntegrableStatement`,
using its essential square-integrability and central character clauses.
`factor_scalars` computes the character of a head starting at any member of
the given segment. A finite-order unit has normalized absolute value one
by injectivity of positive integral powers on nonnegative reals. Consequently
the determinant twist contributes one on scalar roots of unity, so the
character there is the original base character raised to the length of the
new segment. `whole_power` compares a supplied character with the one from
the central character clause by evaluating both on a nonzero vector.

For positive block sizes `a` and `b` summing to the degree and with `a` divisible
by the base rank `R`, `pair_factors` gets divisibility of `b` by subtraction.
It invokes `divisibleBlockSegmentJacquet` and evaluates the two prefix sums of
block lengths. The resulting heads have lengths `a / R` and `b / R`. The second
starts at the original base, and the first starts at its twist by the length of
the second. Applying `factor_scalars` to each head gives the two characters and
verifies the linear hypotheses used in Jacquet transfer. This argument concerns
only representations of the linear groups.
