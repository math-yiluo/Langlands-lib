# The ordinary GL₂ principal series on the regular locus

For two multiplicative characters $\chi_0,\chi_1$ of $F^\times$ with open
kernels, `rankTwoLinearPrincipal` is normalized product induction of the two
lines $\chi_i\circ\det$ from the singleton blocks. This is a specialization of
`LocalFieldData.normalizedProductInduced` to the ordinary principal series
needed in the rank-two character lift.

`rankTwoLinearPrincipal_admissible` uses the open kernels to prove smoothness
of the two lines, then finite dimensionality and preservation of admissibility
by normalized induction.

`rankTwoLinearPrincipal_character` supplies a function $b$ with the specified
`HasCharacterValue` on every regular semisimple element. On the split locus,
for $x=g^{-1}\operatorname{diag}(d)g$ with distinct entries, it satisfies

$$\Delta(x)b(x)=\chi_0(d_0)\chi_1(d_1)+\chi_1(d_0)\chi_0(d_1).$$

The proof applies `inducedCharacterFormula_of_twisted` to
`twistedInducedCharacterFormula`. The inducing lines are irreducible by their
dimension. On the two representatives from `rankTwo_isLeviClassSystem`, the
character of the Levi representation equals its trace by finite dimensionality.
`trace_map_piTensorProduct` multiplies the two scalar traces, and
`rankTwoLeviClasses_weight` cancels the discriminant weights. On nonsplit
regular elements the empty system gives zero. Choosing zero on the remaining
singular elements gives a function supported on split classes. Uniqueness of
local character values recovers the formula for every choice of diagonalizer.
No irreducibility hypothesis is needed for the induced representation itself.
