# Choosing common measured charts for identity comparisons

In MW III.6.1 (1), p. 376, and III.6.3, p. 383, the quasi-split inner
comparison can be made in common coordinates. The order in VI.5.8,
pp. 703–704, calls for that direct argument independently of VI.5.6.
`DescentEndpointIdentityStatement` states an auxiliary choice principle
for applying this convention simultaneously to the rows of VII.5.8–9,
pp. 828–833.

`DescentEndpoint.Identity T` presents the two groups by a single pinned
group, with the rational cocharacter map equal to the identity.
This algebraic condition alone says nothing about choices of tests
or Haar measures in an arbitrary `Presentations`.

`CommonCharts` designates the triples and sets of places needed for the
direct argument by `uses`. For each such identity triple at a good set of
places it specifies one `SelfComparison`. Thus the ordinary coefficient,
local pins and chart are shared by the two sides, with equal ambient Haar
measures, compatible local specializations, the germ conditions and the
finite-slice condition. These measured data are hypotheses. They are
indexed independently of the individual tests and are shared whenever
a triple and set of places recur.

Given an initial selection $M$, there is one selection $N$ realizing
all these choices and agreeing with $M$ elsewhere. One can decide first
whether the pins agree, transport to one pin and use the prescribed model
exactly when the map is the identity and the comparison is designated.
All proofs of the side conditions are immaterial to the choice. By the
identity clause of `NonstandardScalarIdentityStatement`, each replacement
satisfies correspondence outright. Hence for every $n$, `M.Below n`
implies `N.Below n`. The selection itself requires no cost induction.

For the covering application a row in the new selection with `Identity`
and `uses` has exactly the measured presentation for direct comparison.
The covering data and the germ pair must be supplied for this selection.
The statement does not transport arbitrary tests between different charts.
