# From ordinary comparison on pure tensors to unitarity at a fixed degree

`OutsideDegreeStatement` is a conditional form of the unitarity step of
Arthur, *The Endoscopic Classification of Representations*, §7.4,
(7.4.7)–(7.4.16), and Mok, *Endoscopic Classification of Representations of
Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.10). Occurrences are retained
as in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Theorem 5.4.1, pp. 102–103.

Fix a $p$-adic field and a local system over its Weil group. Assume
`PadicCoPrinciples`, `PadicRowsThrough` through standard degree $N$ and
`PadicPrior` strictly below $N$. The general implications assumed are
[principal reduction](LocalPrincipalReduction.md), [positive component
prescriptions](LatePositive.md), [assembly](LateAssembly.md), [Hecke fibre
specialization](LateHeckeFibre.md), [stable values](LateStableValues.md),
[stable evaluation](LateStableEvaluation.md) and [comparison after
cutting](LateCutComparison.md).

For every index of degree $N$, given the lower conclusions, restricted
comparison and all-parameter relations on the component rows, suppose
`LocalSystem.OrdinarySources` holds in every `GlobalCase`. These are the
positive-degree nontempered parameters with distinct good factors. Require
simple lifts, auxiliary places, finite arithmetic data and auxiliary
transfers with the early relations. For each choice of auxiliary rows and
signed assembly, require an ordinary origin and chart, pair factors with
signs and `OddPairs`, and [pure comparison](OutsideOrdinary.md). This last
condition includes the additional local sources, remaining tests and
matching on tensor generators.

At every index of degree $N$ the conclusion gives the all-parameter
relations and [square input](HeckeSquares.md) on the component rows,
`UnitaryStage` for the original system, and positive invariant forms for
every occurrence of every parameter. The construction of the ordinary
sources and final spectral comparison at degree $N$ remain separate issues.
