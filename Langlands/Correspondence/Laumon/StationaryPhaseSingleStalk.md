# A surviving stalk in the stationary phase decomposition

Laumon's stationary phase at infinity, Proposition (2.3.3.1), printed
p. 161, identifies the target nearby stalk with the product of the
vanishing-cycle stalks outside an open of lissity. Its use in Proposition
(2.5.3.1), printed pp. 165–167, includes both a zero product and a product
with only one possibly nonzero factor.

The inclusion of a factor in a product uses the identity in that factor
and zero maps in the other factors. If the product is zero, the inclusion
followed by the projection makes the identity of the factor zero.
This proves `isZero_infiniteFourierSingularStalk_of_isZero_targetNearbyStalk`.

If all other factors vanish, the chosen inclusion and projection are
inverse. The product universal property checks their composite on each
factor. `infiniteFourierStalkRestrictionIso_of_isZero_other` takes this
isomorphism for the product supplied by
`IsInfiniteFourierStationaryPhase`. Its forward map is the given
stationary phase restriction.
