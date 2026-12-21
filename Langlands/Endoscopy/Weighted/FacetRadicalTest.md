# From the radical Jacobian to the finite Levi test

This module separates the measure comparison of Waldspurger,
*Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*,
§5.3(7)–(9), pp. 1790–1791, from the finite sum on the Lie grade. It uses
the same normalization for the radical term of Lemma 5.4.

## Measure statement

`RadicalMeasureStatement` concerns two realizations of the same transport
with the hypotheses on characteristic, rank, invariant metric and positions
of `FaceAverageStatement`. In each field there is a parabolic with roots
\(q\) and Levi roots \(T\), and a full position compact with the specified
reduction. For every rational depth \(d\) the statement asks for a common
integral functional \(w\) on the character lattice and a common positive
integer \(c\). On the ambient roots \(R\), the vanishing set of \(w\) is
\(T\) and its nonnegative set is \(q\). The grid of step \(1/c\) contains
\(d\), the values of the position on the roots, and the finite valuations
of rational Lie coordinates in both fields.

The two `Inherited.Parabolic.RadicalMeasure` structures realize \(w\)
by rational cocharacters in the two chart tori. In each field, the Lie
algebra of the corresponding dynamic radical has additive Haar measure
\(dN\) giving its intersection with the depth-zero lattice mass one.
Write \(P=LU\) for the given parabolic, \(K_v\) for the full compact,
and \(Z=\operatorname{Ad}(l^{-1})X\) for a Levi conjugate of the image
of the given regular toral element, viewed in the ambient Lie algebra.
For any Haar measure \(du\) on \(U(F)\), the required change of variables is

\[
 \frac{\Delta^G(X)^{1/2}}{\operatorname{vol}_{du}(U(F)\cap K_v)}
 \int_{U(F)} f(\operatorname{Ad}(u^{-1})Z)\,du
 =
 \Delta^L(X)^{1/2}\int_{\mathfrak u(F)} f(Z+N)\,dN .
\]

Here the two factors are `lieDiscriminantFactor` evaluated on the
respective images of the original element. The assertion includes positivity
of the denominator and integrability on the left whenever the restriction
in the right integral is integrable. All choices precede the regular element,
the Levi conjugation and the integrand. This module states the existence
of these data. `ParahoricRadicalStatement` gives the related change of
variables for a smooth integral model with an integral cocharacter.
Identifying that normalization with the full fixer and Lie lattice of
a chart is part of the measure problem here.

## Finite test and translation

`Transport.radicalTest` multiplies `radicalAverage` by `radicalRatio`.
The average extends a Levi grade element by zero and adds the elements
of the positive radical grade with equal probabilities. The ratio is the
volume of the depth-\(d\) radical lattice relative to depth zero, expressed
through the orders of the intermediate positive grades. In particular this
function uses only common data and the input test.

`RadicalMeasure.integral_test` proves the formula on the stabilizer quotient
given the measure data, vanishing of \(w\) on \(T\), a compatible Levi
slice, finite grades and `RadicalIntegralStatement`. On a representative
\(l\) the latter statement supplies integrability on the additive radical
and evaluates the integral. Applying the change of variables above gives
the Levi discriminant factor times the inflation of `radicalTest`. The scalar
passes inside inflation since both extensions vanish off the Levi lattice.

For a motion sending the old compact to a new one, `radicalMass_moves`
identifies the denominator with the radical mass at the new position.
`test_moves` rewrites the test for \(unx\) using \(yn=nx\), where \(y\)
lies in the new compact. The motion transports the inflation, stability
preserves its support, and equivariance acts on its argument by the inverse
of the permutation induced by \(y\).
