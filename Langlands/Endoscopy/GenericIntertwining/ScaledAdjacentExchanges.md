# Adjacent line tests with independently scaled measures

For each ordered adjacent pair \(P,Q\) in `parabolicsWithLevi std M`,
`ArthurNormalization.ScaledAdjacentExchanges` asks for positive constants
\(u,v\) giving `HasRadicalExchange` for
\(u\,\xi_{P,Q}\) and \(v\,\xi_{Q,P}\). The constants can depend on the
pair. This variation on `AdjacentExchanges` allows geometric coordinates
whose measures come from a common Haar measure on the intersection
of radicals.

`ScaledAdjacentExchanges.adjacentLineTests` gives the line tests in
`PadicAdjacentRegularityStatement` for the **original** family \(J\).
It uses an invariant positive form on the smooth inducing representation,
height data for the chosen compact open, meromorphic realization of the
integrals with measures \(\xi\), the comparison `PlancherelOn` for \(J\),
reflected block pairs, a weight partition and oriented weights.

## Proof

The dense open return identity is the given Plancherel comparison.
For the adjunction part, distance one implies \(P\ne Q\). Multiply
entries starting at \(P\) by \(u\), and all other entries by \(v\).
By `RescaledLineTests` this preserves meromorphy and changes the measures
of realization accordingly. `HasRadicalExchange.reflectedCompactPair`
now applies to the two entries in question. The unique separating Levi
has opposite weights. As in `AdjacentExchanges`, `norm_adjacent` supplies
the norm identity in every real direction, so `dense_adjointTests` gives
adjunction on a dense set of lines.

On each of those lines `FlatPicture.operator_rescale` gives the two
operator scalars. Apply `AdjointTests.unscale` with the source test map
multiplied by \(\sqrt v\) and the target test map by \(\sqrt u\).
The latter stays injective by positivity of \(u\). The test points and
normalizing functions stay fixed throughout. This deduction uses no
composition comparison for the modified family.
