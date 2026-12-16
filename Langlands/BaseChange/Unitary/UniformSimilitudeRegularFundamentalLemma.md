# Uniform regular spherical matching for relative similitudes

`UniformSimilitudeRegularFundamentalLemma` quantifies
[`UnramifiedSimilitudeRegularFundamentalLemma`](SimilitudeRegularFundamentalLemma.md)
over every characteristic-zero nonarchimedean local field \(F\) and every
positive matrix size \(n\) in the universes used by the unitary chart.
The base field and the six parameters for the datum all have universe level
zero. This is exactly the first premise of
[`UnitaryRegularFundamentalLemmaOfCore`](../../Shimura/Unitary/UnitaryRegularChartFromCore.md).

For each datum the hypothesis on the two tests is `IsNormPair`. It requires
bi-invariance under the respective hyperspecial levels and agreement of the
normalized Satake transforms under the norm on unramified characters.
`RegularStableMatching` requires finite representative families for the
ordinary stable class and twisted norm fibre at every regular semisimple
base element. The orbital integrals must exist and their stable sums must
agree with compatible centralizer and quotient measures. If the norm fibre
is empty, this forces the ordinary sum to vanish. The quantifiers include
both field and split quadratic coefficients and all cyclic unramified
étale extensions allowed by `UnramifiedSimilitudeDatum`.
