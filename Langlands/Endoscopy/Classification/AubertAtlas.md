# Principal charts for an exchanged pair of keys

`GLComparison.Coordinates.install` records a single measured rational matching
problem at a packet key `x` and its partner `s.original`. Its input atlas supplies
the other entries. This construction connects the point normalization in
`PacketMatching` to the principal geometry in `AubertPrincipalGeometry`.

For matching data `M`, `M.Whittaker` supplies factor terms, a unit scalar and
the equality of the transfer factor times the twist root with the prime
factor times this scalar. `Whittaker.datum` combines that equality with the
convergence, representatives and measure compatibility already in `M`.
`Whittaker.chart` uses the continuous group isomorphisms of the two orbit
charts, their measure identities and the intertwining of the twist.

`Atlas.uses_chart` identifies the resulting matching predicate on tests by
`MatchingData.matches_fixed`. `Coordinates.installed` proves this at both
keys. The connected chart at the partner is transported along the equality
of the packet groups. If the keys coincide, the two maps on the general
linear group must agree after transport. This hypothesis ensures that the
second update preserves the first chart even in that case.

`Coordinates.installed_row` then applies `Transfers.UsesMatchingData.row`
from `AubertRowScale`. Equality of the packet groups identifies the correction
units, so the same scaled factors work at both keys.

`GLComparison.onAtlas` retains the complex, representation and operator over
the resulting row table. For a scheme model, `geometry_onAtlas` applies
`PrincipalGeometry.ofFactors` with the two matching identities just proved.
It assumes the orbital measures, agreement of Haar measures, compatible
factors and their normalization, ordinariness and connected reductivity on
the classical side, chart agreement at coincident keys, cut data, reductive
Levi points and the rational ray condition. It establishes principal geometry
for the updated atlas. It makes no identification of an arbitrary preexisting
principal entry with the chart inserted there.
