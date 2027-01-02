# The local factor on an ordinary orbit

`LeviFactorTransportStatement` is a derived invariance property of local
orbital induction for Arthur, *A stable trace formula I. General expansions*,
§1, pp. 16–22, (1.4), (1.6) and (1.7). It assumes
`LeviPlaceIwasawaStatement` and `RadicalDisplacementPairStatement`.

Fix a `PlaceIntegral` $D$ and Haar families $P,Q$ on the source and
target. Fix the global source component $i$ and a place $s$. Let $x,g$
be points on the localized source component and let $z$ belong to the
local central torus, with image $e(z)$. For any nonnegative $t$,
$$
 D.\mathrm{NormalizedFactor}(P,Q,i,s,e(z)gxg^{-1},t)
 \quad\Longleftrightarrow\quad
 D.\mathrm{NormalizedFactor}(P,Q,i,s,x,t).
$$
This equivalence needs no regularity assumption. It transports any
existing witnesses. It does not assert existence or compare choices of
parabolics and measures attached to distinct global components.
