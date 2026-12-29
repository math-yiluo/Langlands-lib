# Laurent continuation of the weighted trace

`twistedBlockSpectrum` proves the
[finite block criterion](TwistedBlockSpectrum.md), using both named
weighted character results as hypotheses.

The complexification of a finite phase polynomial is a finite sum
of monomials times constants. Each summand belongs to `regular Λ`,
and `Schwartz.monomial_contour` at shift zero recovers the phase
polynomial. For numerator \(n\) and denominator \(c\) take the
function \(\mathcal L(c)^{-1}\mathcal L(n)\). If the clearing
product is \(\mathcal L(c)q\), then wherever that product is
nonzero the quotient times the product equals \(\mathcal L(n)q\).
This last polynomial is regular. No cancellation is needed at a zero
of the clearing product.

For one family of block traces, `IntegratedPolynomialStatement`
gives factorization of the integrated action. Use this factorization
with `WeightedCharacterStatement` to obtain a global weight agreeing
with the prescribed blocks. Applying the polynomial integration
formula at this weight and a fixed test gives a block denominator,
a scalar phase numerator and smoothness. The restriction of the
complex quotient above equals the resulting trace at every imaginary
parameter.

Induct on the complex span of distribution families. For sums and
scalar multiples, the continuations have the same linear combinations
as their imaginary restrictions. The coroot conditions follow from
`isCorootRational_add` and `isCorootRational_add_smul`, and smoothness
follows on each finite real coordinate space by addition and constant
scalar multiplication. Apply this to the family obtained by the
specified dual projection at each higher level.
