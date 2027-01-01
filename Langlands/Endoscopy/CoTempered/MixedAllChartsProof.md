# Constructing the mixed comparison from charts and source Levi properties

`MixedAllCharts.allCharts` proves `MixedAllCharts.AllChartsStatement`. For the given alignment and chart data, it constructs a witness of `MixedAllSource.Data` with the original component map `T.move`, Aubert duality `U.J` and expansion `E`. The general results in `Lemmas` and the charted change of keys `hK` remain hypotheses.

The two marked lists reflect the split of the hatted parameter in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6, proof of Lemma 7.6.2, p. 135. At the marked flip one occurrence of the inducing GL block forms the negative factor. The positive factor retains the mixed block. The construction below supplies comparison data for this calculation.

## From charts to a principal identity

For a family $Z$ and keys $a,b$, `positive` extracts `GLMatching` for $Z$ at $a$ from the source chart and for the exchanged family at $b$ from the target chart. A supplied construction `pairs` uses these matchings to produce a row pair. The final clause of `PositiveRows` applies to **every** row pair $P$. For each one, take

```lean
let Y := (hK R.continuous C P).choose
```

This is the change of keys with scalar $P.β$ for which `Charted` supplies the six source Levi properties. `P.β_sq` gives $P.β^2=1$. Applying `Y.principal_of_levis` with `TransportXuStatement` and those properties gives the principal Aubert identity at $a$ with input `(D.L a).extendedTheta` and output `Y.twisted`.

## The two marked positive factors

Write $s_1$ for the inverse image of the marked flip under `T.move`. For every hatted family $Y$, `d.rows` gives charts at zero for the full list and at $s_1$ for the list without its last entry. The index `Y.k.castSucc` of the mixed block belongs to both lists, with index `Y.k` in the shorter one. `MixedAmbientFamily.shape` uses the Weil model, its constituent and the conjugacy of the mixed block to give the same shape witness for both constructions.

The singleton equality `A.facts.minus` lets `HattedDegreesStatement` identify the two total dimensions with the positive target degrees at zero and at the flip. The equations `T.move 0 = 0` and `T.move s₁ = P.p.component P.p.flipAll` put these degrees in the required form. With the positive block dimensions from `Hatted`, the lemmas `exists_rowPair_whole` and `exists_rowPair_plus` now give the constructions required by `positive`. Both use ordinary exchange at the mixed block.

## The remaining factors

At each other label, alignment gives $a.G=b.G$ on the chosen side. For nonzero source degree the family in `Side` thus satisfies

$$
\sum_j d_j = \deg(b.G) = \deg(a.G) > 0.
$$

`principalRows` applies `RowContext.existsRow` to the family and its exchange, using `swap_parity` to preserve common parity. The two chart matchings identify these Arthur rows with the corresponding GL rows. For a tempered list, `MixedTemperedSignStatement` supplies the terminal sign `MixedCross.sign`. For a mixed block with tempered complement, `RowPair.ofOrdinary` uses `MixedOrdinarySwapStatement`. In either case `positive` gives the principal identity for the resulting pair. The private lemma `principal` adds the source test matching `ToGL` supplied separately by `Side`.

This argument covers every remaining nonzero positive side and each nonzero negative side whose target lies outside the co-tempered range. The construction copies the marked test matchings and the degree-zero normalization. It retains the row context, infinitesimal classes, parities and Weil data, using `d.lift` to express the involution's triviality criterion for the original lift.
