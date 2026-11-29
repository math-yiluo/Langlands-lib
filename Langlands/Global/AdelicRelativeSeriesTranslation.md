# Translation polynomials of relative Eisenstein sums

`NestedLeviParabolic.RelativeSeriesTranslationStatement` concerns the
relative sum of a function on adelic points. The function is invariant
under the smaller parabolic quotient subgroup and its relative series
is absolutely summable. A finite decomposition of the function into
polynomial orbits along the smaller parabolic is supplied, with raw
labels \(\lambda_i\) and degree bounds \(d_i\).

For each positive split point \(a\) of the outer parabolic, the relative
sum is killed by the product of \(X-z_i\), each raised to the power
\(d_i+1\), evaluated at left translation by the adelic image of \(a\).
Here \(z_i\) is the value at \(a\) of the parameter obtained by
restricting \(\lambda_i\) to the outer split component.

The proof applies `relativeEisensteinSeries_shift_finsetSum` with the
same shift at every index. It evaluates the polynomial first in the
commutative group algebra of the positive split component, then maps
the result to the shift operators on adelic functions. The evaluation
law for `nestedSplitParameter` identifies the roots, and
`isTranslationPolynomialSolution_iff_aeval` gives the pointwise
translation equation. The absolute summability assumption is on the
series of the full function.

This implements the restriction of raw translation exponents under
relative Eisenstein summation in the calculation of Lapid (13).
Adding or removing the half modulus in the labels is a separate
parameter comparison in the application to Delorme (4.4).

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), (12)–(13), pp. 321–323.
- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107, (4.2)–(4.4), pp. 16–17.
