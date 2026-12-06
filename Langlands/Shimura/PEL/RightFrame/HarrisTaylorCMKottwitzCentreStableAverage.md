# Stable orbital values of the compact central average

Let \(Z_1=Z(\mathbb R)\cap G_1\) and let \(\chi\) be a continuous
character of the full real centre. `centralAverageTestFunction` forms
\[
f^{Z_1}(g)=\int_{Z_1}\chi(z)^{-1}f(zg)\,d\nu(z)
\]
for a finite Borel measure \(\nu\) on \(Z_1\). Compactness of \(Z_1\)
gives compact support on the norm-one group, and the smoothness and
positive-scalar covariance follow from the corresponding central
integration lemmas.

`isCentrallyCovariant_centralAverageTestFunction` proves full central
covariance for left-invariant \(\nu\). It decomposes a central point as
a positive scalar times an element of \(Z_1\), and applies covariance
under the two factors. `hasTrace_centralAverageTestFunction_iff` uses
the identity of integrated operators for probability \(\nu\) and
central character \(\chi^{-1}\).

`hasStableOrbitalValues_centralAverageTestFunction` assumes that
\(\nu\) is a probability measure and that the complex coefficient
representation has central character \(\chi\). It proves that the
averaged test satisfies the same stable orbital formula as \(f\).
For each semisimple representative, write \(j\) for the closed
embedding of its orbital quotient into \(G_1\) and \(F\) for the
corresponding multiplier slice of \(f\). The joint integrand at
\((z,q)\) is \(\chi(z)^{-1}F(zj(q))\). Its support is contained in the
product of \(Z_1\) and the preimage under \(j\) of
\(Z_1^{-1}\operatorname{tsupport}(F)\), with \(Z_1\) viewed inside
\(G_1\). This product is compact, so the joint integrand is integrable.
Fubini's theorem and interchange with the finite signed sum express the
stable orbital integral of the average as the integral of the weighted
stable orbital values in the centrally translated measure packages.

A nonelliptic stable class has zero value throughout the average.
For an elliptic class, compact central translation preserves the
compact-form sign and the compact centralizer volume. The coefficient
trace acquires the factor \(\chi(z)\), which cancels the integration
weight. The integral of the resulting constant equals that constant
because \(\nu\) is a probability measure. Individual orbital integrability
of the averaged test follows from its smoothness and compact support on
the norm-one group.

This compact-centre projection preserves the stable orbital values
of Kottwitz's Lemma 3.1 in *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992),
printed p. 659. Lemma 3.2 there gives the trace of the packet average
for the inverse central character. Equation (4.1) and Lemma 4.1 on
printed p. 660 give the trace formula and its regrouping by stable classes.
