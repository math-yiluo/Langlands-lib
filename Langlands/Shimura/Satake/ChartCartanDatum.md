# Cartan data of an unramified chart

The module `Langlands.Shimura.Satake.ChartCartanDatum` defines `chartCartanDatum`
for the Iwasawa valuation of a positive-rank unramified chart at a place
unramified in \(K\).

The datum combines the dominant representatives of `exists_cartan`, the
dominance order and finite lower sets of `ChartTriangular`, and the finite
double cosets of `finite_doubleCosets`. Its support condition follows from
`chartValuation_dominanceLe`, since a left coset in \(K_p\mu(p)K_p\)
can be represented by \(k\mu(p)\) with \(k\in K_p\).
This makes the Cartan decomposition and triangularity used in Cartier,
*Representations of \(p\)-adic groups: a survey*, Corvallis I (1979),
§4.2 (printed p. 148), available in the form required by
`CartanDatum.satake_injective`.
