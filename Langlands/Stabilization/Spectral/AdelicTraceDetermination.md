# Determination by adelic tests with omitted units

`AdelicTraceDeterminationStatement` compares two semi-finite coefficient
families \(a,b\) on one `AdelicSpectrum`, with common spectral norms.
The spectrum indexes irreducible representations whose ordinary test
modules are pairwise inequivalent. Equality here means equality of
coefficients in that indexing, with the same chosen twist on each
representative.

`AgreeOnUnitTests` means that for every sufficiently large finite set
\(V'\) of finite places, the two functions of the test agree on all
compact-finite tests with the unscaled unit outside \(V'\). All infinite
places are displayed. The displayed test may depend jointly on the
displayed variables.

1. For each fixed \(\nu\), agreement of the two traces at \(\nu\)
   is equivalent to equality of their coefficient families at \(\nu\).
2. For fixed \(V,\nu,c^V\), the analogous equivalence holds for the
   traces of the parts at this pair of labels. The selection still uses
   \(V\) when the test is taken at \(V'\supseteq V\).
3. If the full test space admits the separating multipliers of
   [`AdelicMultiplierSeparation`](AdelicMultiplierSeparation.md),
   agreement of the full traces is equivalent to \(a=b\).

This is the coefficient comparison behind the use of independence in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.3–4, pp. 1208–1213. The assertions at fixed labels allow
infinitely many components with that label, subject to the finite-type
conditions. The third assertion leaves the realization of the
multipliers as an explicit hypothesis. The comparison uses actual
adelic test functions and makes no assertion identifying a local
invariant quotient.
