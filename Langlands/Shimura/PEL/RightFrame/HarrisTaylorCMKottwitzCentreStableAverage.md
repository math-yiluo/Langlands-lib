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

`hasStableOrbitalValuesAt_centralAverageTestFunction` assumes that
\(\nu\) is a probability measure and that the complex coefficient
representation has central character \(\chi\). The stable orbital
formula at every compact central translate of a point implies the
formula at that point for the averaged test.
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
because \(\nu\) is a probability measure.

`hasStableOrbitalValues_centralAverageTestFunction` applies the pointwise
result on the whole semisimple locus, which compact central translation
preserves. Individual orbital integrability follows from smoothness and
compact support on the norm-one group.

## Source

R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), 653–665, registered as
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
Section 3 gives covariance under the positive split centre on printed p. 658,
and the stable orbital and packet-average trace formulas in Lemmas 3.1–3.2
on p. 659. Equation (4.1) and Lemma 4.1 on p. 660 give the trace formula
and its regrouping by stable classes. [Original article](https://doi.org/10.1007/BF02100620)
