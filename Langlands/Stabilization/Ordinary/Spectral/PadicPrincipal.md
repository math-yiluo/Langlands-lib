# Stable orbital sums in the principal spectral residual

Arthur, *A stable trace formula I*, pp. 5 and 21, sums the ordinary
orbital integrals over the rational conjugacy classes in a strongly
regular stable class. The stability assertion in Local Theorem 2(b),
§6, p. 88, concerns the spectral residual obtained by the analogue
of (6.3), pp. 83–84. This module gives a sufficient condition on the
remaining transfer rows in `PadicInvariant.residual_zero`.

## Changing rational representatives

Let \(X\) be a nonarchimedean `SourceSpace` with a `StableSource`
\(R\). This includes the quasisplit inner hypotheses, trivial
twisting character, coherent orbital measures and chosen finite
transversals of the regular stable classes. Use the normalized
orbital integrals \(O_q\) in those measures.

`StableCoefficients` specifies a finitely supported row \(r\) on a
single stable class \(p\). For every rational class in it the sum
of the coefficients over that class must be the same \(c\).
`of_representatives` constructs such a row by assigning \(c\) to
one representative of each rational class. The transversal may be
different from the one in \(R\). Coverage gives the required term
in each sum and uniqueness excludes all others. The zero coefficient
case has empty support.

For a general such row `evaluate` proves
\[
 \sum_q r(q)\,O_q(f)
   = c \sum_{t\in R(p)} O_t(f).
\]
It chooses a representative in \(R(p)\) for each point of the
support and partitions the finite sum into fibres. Uniqueness in
the transversal identifies each fibre with the corresponding
rational class in the support. `Source.index_normalized_conj`
and the trivial character give equality of the normalized integrals
on each fibre. `sourceStabilityLaws` identifies the sum on the right
with the evaluation of `stableRow`. Consequently the row on the
left vanishes on the stable kernel.

## Application to the height comparison

In characteristic zero, `PrincipalTest` specifies an ambient compact
representative for the given test and identifies its rational
orbital values with the ordinary source values after inclusion in
the larger test space. For each remaining translate, every regular
matching row must be the extension by zero of a row satisfying
`StableCoefficients`. `row_zero` changes indices in this finite sum.

Under the geometric, descent and induction hypotheses of
`PadicInvariant`, `principal_stable` takes an invariant distribution
whose value on each test is represented by such a residual. It
lifts an arbitrary element of the stable kernel to a test and
applies `row_zero` and `residual_zero`. This gives membership in
`stableDual`, the annihilator of the stable kernel. `off_principal`
gives the zero distribution when the proper sum includes every
translate. In this case no comparison of rational representatives
is needed.

The rank induction and compact transfer use the conditional argument
of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.4.4–5, pp. 1191–1196. The identification of the
proper set and the realization of residuals and matching coefficients
for given endoscopic data are hypotheses. The conclusions are on
the indicated orbital quotients.
