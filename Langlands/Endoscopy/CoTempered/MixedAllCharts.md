# Charts and Levi hypotheses for all factors of the mixed comparison

`MixedAllCharts.AllChartsStatement` is a conditional reduction for the exchange of the two special linear factors in AGIKMS §7.6, case (c), especially the comparisons in Lemmas 7.6.1 and 7.6.2. It constructs `MixedAllSource.Data` for the given occurrence map, Aubert family and expansion. This formulation separates the GL argument of §§4.1 and 4.5 from the principal transfer calculation at the connected group.

## Hypotheses

Fix the key change result `hK` of `MixedChartedKeys`. For a family `Z` and keys `a,b`, `Charted` requires the charts of `ChartedKeys` over one normalized matching datum. These compare the family at `a` and its exchange at `b` using common GL coordinates. The matching datum and charts may vary from one pair of keys to another. For each row pair the change selected by `hK` must have `HasSourceLevis` for the specified duality. These are the twisted induction, induction, descent, Jacquet, sign and duality properties for the complex with both charts set to the source chart. This condition concerns every row pair and by itself gives no row existence.

For an aligned pair let $s_1$ be the inverse image of the flip of the added GL block. The hypotheses in `Data` distinguish three situations.

* At $0$ and $s_1$ require charts on the positive keys for every hatted family, respectively for the whole list and the list without its last member. Smooth matching is assumed from connected tests to GL at the source and from GL to connected tests at the target.
* At the other labels `Side` is required for every positive factor of nonzero degree and for each negative factor of nonzero degree with target outside the co-tempered range. It includes source matching to GL and a charted family of the target degree, with positive dimensions and a common parity. The family may be entirely tempered or tempered away from one block of shape $\phi_0\boxtimes S_2$.
* The action and sign of duality in degree zero are assumed to be the identity and $1$. The co-tempered negative comparisons are handled separately in `MixedAllSource`.

The common row context uses the lift of the original local data. The infinitesimal classes, parity, Weil models and realization of the exceptional block are as in `MixedAllSource.Data`.

## Reduction

`Lemmas` collects the results on Arthur rows, ordinary exchange in the mixed case, the tempered sign, the square of a terminal sign, principal transfer from Levi hypotheses, mixed shape and the two hatted degrees. The degree and shape results make the two distinguished lists eligible for the GL calculation. The other lists use the tempered or mixed calculation according to their shape. Chart transport and the Levi properties then give the signed principal identities. This module states that reduction. Its theorem `source` applies the reduction and `MixedAllSource.source` to obtain `MixedAllRows.Source` for any property following from the prescribed component map and duality, under the additional hypotheses of that theorem.
