# Induced coefficient growth on a closed minimal chamber

Let \(P_0\) be a minimal parabolic pair. A pair \(P\) is standard relative
to \(P_0\) when its split part lies in that of \(P_0\) and its parabolic
subgroup contains that of \(P_0\). This is the standard position in
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), IV.1.1, p. 75.

For Langlands data \((P,\sigma,\nu)\), let \(a\) be the trace-form dual of
\(\operatorname{Re}\nu\) in the split part of \(P\). The extension of
\(\operatorname{Re}\nu\) to the minimal split part is \(H\mapsto B(a,H)\),
where \(B\) is the trace form. `InducedClosedChamberGrowthStatement`
asserts that the coefficient of \(\exp(tH)g\) between two Harish–Chandra
vectors is bounded in absolute value, for all sufficiently large \(t\),
by a constant times
\[
  \exp\bigl(t(B(a,H)-\rho_{P_0}(H)+\varepsilon)\bigr).
\]
Here \(g\) is fixed, \(H\) is in the closed positive chamber of \(P_0\),
and \(\varepsilon>0\) is arbitrary.

The estimate comes from the spherical majorant in Borel–Wallach IV.4.8,
pp. 85–86, together with the estimate for \(\Xi\) in IV.1.6(1), p. 77.
The spherical inequality extends to chamber walls by continuity, and the
polynomial factor in the \(\Xi\) estimate is absorbed by
\(\exp(t\varepsilon)\). In the Iwasawa convention \(x=n\exp(H(x))k(x)\)
used in the majorant, right multiplication by \(g\) adds the bounded
term \(H(k(x)g)\) to the projection. Thus a fixed right translate
changes only the constant.
