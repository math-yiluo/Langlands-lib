# Continuation of the complex rank-one swap on compact row vectors

`ComplexRankOneRowContinuationStatement` determines the action of an
unnormalized swap numerator on a compact row vector of the two-character
induction. Write \(u\) for the effective exponent difference, \(m\) for the
row power, and \(c\) for the ratio of the additive Haar measure to
Lebesgue measure. After multiplication by \(u+m/2\), the numerator's
compact restriction is the opposite compact row power times the
presentation denominator and the constant \(c\pi\). The upper input row
contributes the sign \((-1)^m\).

On the right half-plane of convergence, the signed chart evaluates the
integral using `ComplexRankOneRowIntegralStatement`. The determinant power
can be taken outside the integral because the compact chart has determinant
one. Changing exponents preserves the input's compact restriction, so the
numerator evaluation and the proposed formula, after clearing denominators,
are entire in the two exponents. The entire identity principle extends
their equality from the open cone of convergence. This gives the formula
for every parameter and every unnormalized presentation.
