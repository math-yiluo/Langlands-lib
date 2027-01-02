# The connected discrete comparison in both summation orders

`Langlands.Stabilization.Global.heckeOrdinaryTotal` proves
[`HeckeOrdinaryTotalStatement`](HeckeOrdinaryTotal.md). Fix the diagram,
the cover `hc`, the ordinary spectral data `P` with hypotheses `h`, and
compatible heights `hh` at the quasisplit sites. For a site `i` with the
conditional principal relevance hypothesis `hp` and any Hecke test `f`,
the goal is precisely `HeckeOrdinaryTotal.Conclusion (h := h) i f`.
The proof applies `HeckeOrdinaryTotal.comparison hc i f hh hp` directly.
The following describes how that theorem supplies the comparison.

## From one radius to the product

By `heckeComponent` the extended test equals the restriction of $f$ on
the chosen component and vanishes elsewhere. At each radius $t\geq 0$,
`atRadius` gives the character expansion on estimated representatives.
It also gives the identity from `shell`,
$$
  \sum_d \iota_d V_d(t) = I_t(f),
$$
where $V_d(t)$ is `value i f d t` on the extended test and $I_t(f)$
is the component invariant trace. The self class, when present, has
weight one and contributes the residual. For each proper class a matching
test exists. In the proof of `target`, the transfer identity in
`heckeProper` identifies each radius term with the residual on that test
at the quasisplit target. Thus `stable` gives radius summability in both
cases, as recorded by `by_class`.

The key to `joint` is that `HeckeAuxiliaryRead.bounded` and `outside`
give **one finite set** of proper classes outside which $V_d(t)$ vanishes
for every $t$. There is at most one self class. Consequently
$d\mapsto\sum_t\lVert\iota_d V_d(t)\rVert$ has finite support, and each
inner norm sum converges. The nonnegative product criterion gives absolute
summability on the product. Summing along its two projections in `both`
now gives the three `HasSum` assertions of `all` with common value
$$
  \sum_{(d,t)}\iota_d V_d(t)
  = \sum_t I_t(f)
  = \sum_d \iota_d \sum_t V_d(t).
$$

## Evaluation on lifts

For every matching test on a proper link, `properTerms` identifies the
**unweighted** sum $\sum_t V_d(t)$ with `stableDiscrete` on every lift
for every compatible target height system. `StableValue` also provides
such a system and lifts for each compatible system. If a valid refinement
and matching test are given separately at each radius, `refined` uses
`Refinement.term_eq` term by term, so the sum has the same value.

For a quasisplit source, `quasi` applies `onLifts`. On each compatible
lift the invariant trace is the common total above and `stableDiscrete`
is the sum of the residuals. Restricting the summable product to proper
classes and summing first over classes gives the proper distribution by
[`on_lifts`](HeckeOrdinarySites.md). Summing first over radii therefore
expresses that distribution as the weighted sum of the proper class totals.
