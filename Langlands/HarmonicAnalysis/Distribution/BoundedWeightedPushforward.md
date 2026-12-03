# Weighted bounds for integrable pushforward densities

On measurable spaces \(X\) and \(Y\), let \(p:X\to Y\) be measurable,
let \(\mu\) be a measure on \(X\), and let \(\nu\) be a finite measure
on \(Y\). `BoundedWeightedPushforwardStatement` assumes \(p_*\mu\ll\nu\),
\(f\in L^1(\mu;\mathbb C)\) and a bounded measurable nonnegative weight
\(w:Y\to\mathbb R\). If every measurable \(S\subseteq Y\) satisfies
\[
  \int_X |f(x)|\,\mathbf1_S(p(x))w(p(x))\,d\mu(x)\le C\nu(S),
\]
then the pushforward of \(f\,d\mu\) has an integrable density \(r\) for
\(\nu\) with \(|r|w\le C\) almost everywhere. The representation holds
against every bounded measurable complex test.

Use `integrablePushforward` for the density and replace it by a measurable
representative. For a measurable set \(S\), test the representation against
\(\mathbf1_S w\,\overline r/|r|\), with the quotient zero at zeros of \(r\).
The target integral is the integral of \(|r|w\) on \(S\). The norm of the
source integral is at most the assumed bound. The set integral comparison
`ae_le_of_forall_setIntegral_le` gives the almost-everywhere estimate.

`map_absolutelyContinuous_of_lintegral_le` supplies an accompanying
criterion for absolute continuity. If a positive almost-everywhere
measurable weight gives domination of the pushforward on nonnegative
measurable tests, testing on indicators of null sets shows that their
preimages are null for the source measure. This applies before restricting
the target to a finite measure set for the density bound.
