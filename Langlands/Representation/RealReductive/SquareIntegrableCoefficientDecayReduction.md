# From scalar asymptotics to the order-zero coefficient bounds

The theorems here take `CoefficientAsymptoticsStatement` as a hypothesis.
They use its closed-chamber growth and integrability criteria in the
normalization described in that module. The conclusion for coefficients
is the form of Harish-Chandra, *Discrete series for semisimple Lie groups II*
(1966), §33, Lemma 65 and Corollary 1, p. 77, specified by
`SquareIntegrableCoefficientDecayStatement`.

## Scalar functions

`nu_lt_top_of_squareIntegrable_function` treats a smooth function \(f\) on
an inner-type group which is finite under the enveloping centre and under
compact translations on both sides, and whose restriction to \({}^0G\)
is square integrable. It gives the order-zero estimates for all real
weight exponents.

Choose a minimal pair realizing the prescribed Iwasawa coordinates.
To apply the integrability criterion, put \(F(g)=f(q(g))\), where \(q\)
projects onto \({}^0G\) along the split component. `ZeroProjectionFiniteness`
shows that \(F\) has the required two finiteness properties. The character
on the split component is now trivial, and \(F\) agrees with \(f\) on
\({}^0G\), so the measure and square-integrability hypothesis are unchanged.
At \(p=2\) the right side of the strict exponent inequality is zero.
Smoothness gives continuity of \(F\), hence boundedness on the compact
subgroup. These facts allow `nu_lt_top_of_strict_leadingExponents` to
apply. The same restriction identity identifies the resulting seminorm
with that of \(f\).

## Matrix coefficients

`squareIntegrableCoefficientDecay_of_asymptotics` applies the scalar
result to \(f(g)=\langle x,\pi(g)y\rangle\).
`isEnvelopingCenterFiniteFunction_coefficient` uses the continuous
functional given by \(x\), the derivative action on the smooth compact-finite
vectors and centre finiteness of \(y\).
`NilradicalVanishing.isKBifiniteFunction_coefficient_of_compactUnitary`
uses the finite-dimensional spans of both compact orbits and unitarity on the maximal compact
subgroup to move the left compact factor across the inner product.
In particular the proof needs neither smoothness of \(x\) nor a scalar
split-central action on the original representation.
