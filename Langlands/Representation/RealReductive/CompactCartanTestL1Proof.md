# The order-zero integral bound away from the walls

`Langlands.RealReductive.compactCartanTestL1` proves
`CompactCartanTestL1Statement` at both free universes. The model is Wallach,
*Real Reductive Groups I* (1988), §7.4.3, printed pp. 244–245, and
§§7.4.4–5, printed pp. 245–247, especially the integral estimate of §7.4.5.
Here the cutoff bounds the individual root gaps in a translated exponential
chart. All Haar measures are as in the statement, with the quotient measure
compatible with the two group measures.

## Choice of weights

Write \(H\subset {}^0G\) for the elliptic Cartan, \(n=|P|\), and
\(D(t)=|\operatorname{weylDiscriminant}(t)|\). `EllipticLength` gives a
constant \(C>0\) and natural \(p\) with
\[
 D(t)^p (1+\sigma(g)) \le C(1+\sigma(g^{-1}tg)).
\]
`EllipticXiIntegration` gives a natural \(r\) such that
\[
 F(t)=\int_{{}^0G}D(t)\Xi(g^{-1}tg)(1+\sigma(g))^{-r}\,d\mu(g)
\]
has finite nonnegative integral over \(H\). This uses the compact conjugation
integral bound of `EllipticCompactIntegration` and the weighted square of the
spherical function. Measurability of \(F\) follows from joint continuity of
the kernel and integration of nonnegative functions.

Set \(q=n+2npr\) and take the seminorm with two empty derivative words and
exponent \(r\). At a cover point over \(t\) satisfying all gap conditions,
`elliptic_test_majorant` bounds \(\varepsilon^q\) times the norm of the
invariant integral by
\[
 \mu_H(H)^{-1} C^r\,\nu_r(f)\, F(t),
\]
where \(\nu_r\) denotes this seminorm. Both sheets are covered by the
absolute Weyl denominator formula.

## Uniformity in the translate

By `exists_translated_exp_bound` there is a neighbourhood \(U\) of zero and
a finite bound \(B\) on the integral over \(U\) of \(F(x_1\exp Y)\),
uniformly for \(x_1\in H\). The first coordinate of the translated lifted
exponential is exactly this argument. For a compact subset of \(U\), use the
pointwise estimate there and enlarge the domain of the nonnegative majorant
to \(U\). The bound on the norm of a Bochner integral by the nonnegative
integral of the norm then gives the claimed real set integral inequality
with constant \(\mu_H(H)^{-1}C^r B\). This step does not assert separate
regularity of the invariant integral. The proof uses only the Schwartz
condition on the test and positivity of the cutoff, so the compact support
and upper cutoff hypotheses require no further estimates.
