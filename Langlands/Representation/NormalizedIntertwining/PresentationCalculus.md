# Scaling and composing rational presentations

The compact model of `RationalFamily` in `Basic` serves as the fixed source and
target for polynomial numerator families. `regularEvalHom` evaluates regular
functions at the character attached to a complex parameter. The regular functions
for the normalizing numerator and denominator evaluate to the two products in
`NormalizingFactor`. The character evaluated on a uniformizer in coordinate `i`
and its inverse in coordinate `j` gives the spectral variable for the pair
`(i, j)`. Polynomial evaluation, products and integer powers of these functions
give the two required regular functions.

The permutation of parameter coordinates pulls back regular functions. On a
character evaluation generator, the pullback evaluates at the permuted group
element. The algebra homomorphism therefore preserves the generated subalgebra.
Pulling a function back and then evaluating at `t` gives its evaluation at `σt`.

`RationalFamily.scale` multiplies the denominator and numerator by their respective
regular functions, using a point where the new denominator is nonzero.
`RationalFamily.compose` multiplies the first denominator by the pullback of the
second and composes the chart numerators in parameter order. For each input
vector, the first numerator is a finite sum of fixed vectors with regular
coefficients. The second numerator applied to each fixed vector, at the permuted
parameter, is polynomial. This gives polynomiality of the composition and the
chart identities give the actual intertwining numerator. The value formula then
follows by pulling the inverse denominators out of the composite.

These are algebraic consequences of the presentation in `Basic` and the factors
in `NormalizingFactor`. They implement multiplication and the parameter change
in the normalization and composition formulas of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1, p. 607.
