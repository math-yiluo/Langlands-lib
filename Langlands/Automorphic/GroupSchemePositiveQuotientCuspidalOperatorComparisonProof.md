# The positive-factor average preserves the full cuspidal operator

The theorem `groupSchemePositiveQuotientCuspidalOperatorComparison` proves
`GroupSchemePositiveQuotientCuspidalOperatorComparisonStatement`. For an
ambient weight \(f\) integrable for Haar measure on \(G(\mathbb A_F)\), the
positive-factor average
\(f^1(n) = \int_{A^+} f(a n)\,da\) is integrable on the norm-one group
\(N = G(\mathbb A_F)^1\). Its norm-one integrated operator on
`fullAEL2CuspidalSubmodule` equals the ambient operator
`fullAEL2CuspidalIntegratedAction` of \(f\).

## Proof

Write \(d(a, n) = a n\) for the multiplication homeomorphism
`normOneDecomposition` from \(A^+ \times N\) to \(G(\mathbb A_F)\), and
\(p\) for the continuous homomorphism `normOneProjection` onto \(N\).

1. **Integrability of the average.** The lemma
   `measurePreserving_normOneDecomposition` states that \(d\) carries the
   product of `normalizedPositiveHaarMeasure` and the Haar measure on \(N\)
   to the Haar measure on \(G(\mathbb A_F)\). Since \(d\) is a measurable
   equivalence, \(f \circ d\) is integrable for the product measure, and
   `Integrable.integral_prod_right` makes the inner integral \(f^1\)
   integrable on \(N\). This is the integrability witness of the statement.

2. **Right translation depends only on the norm-one factor.** The lemma
   `positiveQuotientHomeomorph_rightTranslate` states that the homeomorphism
   `positiveQuotientHomeomorph` from \(G(F)\backslash N\) to the positive
   rational quotient intertwines right translation by \(p(g)\) with right
   translation by \(g\). Since \(p\) is the identity on \(N\)
   (`normOneProjection_normOne`), right translation by \(g\) and by \(p(g)\)
   agree at every point of the positive rational quotient. The pointwise
   almost-everywhere formula `coeFn_quotientL2RightTranslate` then shows
   that the right actions of \(g\) and \(p(g)\) agree on \(L^2\) classes,
   hence on every full cuspidal vector. Moreover \(p(a n) = n\)
   (`normOneProjection_positivePointMap` and `normOneProjection_normOne`).

3. **Bochner Fubini.** Fix a cuspidal vector \(v\). The weighted orbit
   \(g \mapsto f(g)\, R(g) v\) is Bochner integrable in the cuspidal Hilbert
   space (`fullAEL2CuspidalActionIntegrand_integrable`). Changing variables
   by \(d\) (`MeasurePreserving.integral_comp'`) and applying
   `integral_prod_symm` puts the positive integral inside:
   \[
     \int_{G(\mathbb A_F)} f(g)\, R(g) v \, dg
       = \int_N \int_{A^+} f(a n)\, R(a n) v \, da\, dn .
   \]
   By step 2, \(R(a n) v = R(n) v\) for every \(a\), so the inner integral
   is \(f^1(n)\, R(n) v\) (`integral_smul_const`). The right side is the
   value at \(v\) of `normOneFullAEL2CuspidalIntegratedAction` of \(f^1\).
   Extensionality on vectors (`ContinuousLinearMap.ext`) gives equality of
   the bounded operators.

The normalization of \(da\) needs no further constant: the measure
`normalizedPositiveHaarMeasure` is defined so that the product law of
step 1 is exact.

## Comparison with the source

Getz–Hahn (2024) define the adelic quotient \([G] = A_G G(F)\backslash
G(\mathbb A_F)\) in (2.21) and the operator
\(R(f)\varphi(g) = \int_{A_G\backslash G(\mathbb A_F)} f(x)\varphi(gx)\,dx\)
in (9.2), with its cuspidal restriction \(R_{\mathrm{cusp}}(f)\) in (9.4).
By Lemma 2.6.2, over a number field \(A_G G(\mathbb A_F)^1 =
G(\mathbb A_F)\) and \(A_G \cap G(\mathbb A_F)^1 = 1\), and the map (2.22)
from \(G(F)\backslash G(\mathbb A_F)^1\) to \([G]\) is a homeomorphism
intertwining the right actions of \(G(\mathbb A_F)^1\); see printed
pp. 68–69 (PDF pp. 85–86) and pp. 239–241 (PDF pp. 251–253).

In the Library the intrinsic positive subgroup \(A^+\) of the central split
torus plays the role of \(A_G\), `positiveQuotientHomeomorph` is the
counterpart of the homeomorphism (2.22), and the normalized product Haar
law of step 1 identifies Haar measure on \(A^+\backslash G(\mathbb A_F)\)
with Haar measure on \(N\). A weight \(f\) on \(G(\mathbb A_F)\)
descends to the weight \(f^1\) on \(N\) by integrating over the positive
factor, and the theorem shows that the operator on the full cuspidal space
of the positive rational quotient sees only this descended weight. The
theorem applies to all integrable weights, in particular to compactly
supported smooth ones.

Source `getz-hahn-2024-automorphic-representations`,
SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
