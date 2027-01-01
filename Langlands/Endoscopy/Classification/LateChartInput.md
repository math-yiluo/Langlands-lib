# Ordinary arithmetic charts for the restricted discrete comparison

`LateChartInputStatement` specializes the comparison in `LateCutInput` to
the arithmetic coordinates of `OutsideOrdinary`. It is an internal
reduction for the product tests in Arthur, *The Endoscopic Classification
of Representations*, Lemma 7.3.2 and (7.4.7)–(7.4.16), and Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, arXiv:1206.0882v5, §§8.3–8.4, especially (8.4.1)–(8.4.10).
The splitting of the complement into extra finite places and a remaining
factor is a way of obtaining a common outside test.

## The normalized comparison

For a fixed ordinary setup and class expansion, `Assembly.AllGenerators`
requires a vector $Y(f,t)$ of transfer products with scale one for every
distinguished and auxiliary identity test tuple $(f,t)$. Take a pure
complementary test $s$ built from tests $a_i$ at the extra finite places
and a square $b^*b$ in the remaining factor. There must be a vector $w$
such that for **every** $(f,t)$ the adelic test with complement $s$ and
the product `withOutside w (Y f t)` belong together to `cutSpan`. The
origin of $w$ must equal

$$
\left(\prod_i \operatorname{value}_i(a_i)\right)
d\sum_j \operatorname{tr} R_j(b^*b),
$$

using the remaining `TraceData`. Other coordinates are constrained by
the span condition. The same $w$ works throughout the family of variable
tests. The quantifiers allow a new $w$ for each pure complementary test.

`FiniteData.Chart.AllProducts` asks for a finite exceptional set. For
each split of the selected places and each disjoint finite set of
additional places such that every remaining finite place is good and
outside the exceptional set, it requires local groups, coordinate
isomorphisms, second countability and `OutsidePlace.Source`. For every
remaining splitting it requires a remaining test space and trace data
satisfying `RemainingTests`. `AllGenerators` must then hold for every
outside space with the specified root and test spans, complementary
tests and admissibility, and for every expansion of the setup formed
using the zero root. The first conclusion specializes `AllProducts` to
`PureComparison` by restricting the variable tests to squares.

## Inputs at fixed degree

For each `GlobalCase`, assume `PointCharacter` and `ChartSources` for
the same system and key. The latter supplies orbital matching at the
Arthur element, simple lifts, places with finite data and auxiliary
transfers satisfying `Early`. For every auxiliary row choice and
assembly with those signs, it requires component choices to exist,
an ordinary origin and chart over the specified field and extension,
pair factors with signs satisfying `OddPairs`, and `AllProducts` for
those very transfers and signs.

With `TrivialEndpoint`, `PrincipalReductionStatement`,
`OrderedAubertStatement`, `LatePositiveStatement` and
`LateAssemblyStatement`, the second conclusion gives `CutPrior` and the
row system's `EarlierInput` at that index. In particular the latter uses
a single fibre for `Discrete` and `Earlier`. The theorem leaves the
construction of the local inputs, the globalizations, ordinary origins
and pure comparisons as hypotheses.
