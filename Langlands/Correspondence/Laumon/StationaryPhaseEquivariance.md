# Equivariance of the stationary-phase stalk maps

For the Fourier transform over a finite field, with prime ℓ invertible in the field and
an additive character with values in \(\overline{\mathbf Q}_{\ell}\), consider two geometric
points of the strict special fibre of the chart at \(\infty'\) over the special point,
related by the arithmetic Galois transport of a Galois element. The arithmetic action on
vanishing cycles is taken from any system of vanishing-cycles maps satisfying
`VanishingCyclesMaps.IsEquivariant`: for each complex its maps form an arithmetic action
compatible with the vanishing-cycles triangle (`IsVanishingCyclesAction`), and they are
natural in the complex. The proof uses only the compatibility with the triangle.

`IsInfiniteFourierStalkRestrictionEquivariant` states that the stalk restrictions
`infiniteFourierStalkRestriction` at the two points intertwine the transport between the
vanishing-cycles stalks with the action on the stalk of the target nearby cycles at the
rational special point. `InfiniteFourierStalkRestrictionEquivarianceStatement` asserts this
for every finite field, prime, character, equivariant system, input, Galois element and pair of
points. The theorem `infiniteFourierStalkRestrictionEquivariance` proves it. This is the
equivariance relation of Laumon (1987), Proposition (2.3.3.1)(iii), p. 161, for the maps of
SGA 7 XIII (2.1.7.1), p. 101.

The proof starts from `infiniteFourierTargetComparison_equivariant` of
`StationaryPhaseTargetEquivariance`, the equivariance of the strict identity-chart
comparison. Naturality of pullback exchange and the square law for nearby-cycles pushforward
exchange (`strictChartPushforwardExchange_comp_nearbyCyclesAction`) transfer the compatibility
to nearby cycles of the strict direct image. The second square of the morphism of
vanishing-cycles triangles transfers it to the special-fibre direct image of vanishing cycles
(`infiniteFourierExchange_equivariant_of_targetComparison`, through the abstract lemma
`exchange_comp_action_of_comparison`). Pullback to the points, followed by the special-fibre
counit and by the map of coefficient complexes, gives
`infiniteFourierStalkRestriction_equivariant_of_targetComparison`. The arithmetic stalk
transports are identified with coefficient transports by
`pointStalkTransport_eq_pointCoefficientTransport` of `StalkRestrictionEquivariance`.
