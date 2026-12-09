# Partial Euler quotients for the longest permutation

For each positive root `(i, j)`, use the partial spherical Hecke quotient
with argument `n(νᵢ − νⱼ)` and the finite places in `S` omitted.
`kpPartialLongSphericalFactor` multiplies these quotients. The roots are the
inversions of the longest permutation, as in the spherical product of
Kazhdan and Patterson, *Metaplectic forms*, Proposition I.2.4 and
Proposition II.1.2.

The proof takes a common bound for the real parts of the root arguments
from the finitely many bounds for the individual Euler products.
The finite product rule for convergent products over places then
identifies the resulting value with the product of the partial quotients.
The local identification uses the Tate quotient formula for transported
finite Hecke components. Each partial quotient is nonzero in this
region, hence so is their product.

For power-root characters equal to idelic norm powers, each individual
partial quotient has a holomorphic, nonvanishing complementary factor on
the half-plane of positive twisted real exponent. Composing with the
linear root arguments and multiplying gives a factor with these same
properties where all the inequalities hold. The relation to the completed
Hecke functions is obtained by multiplying the individual cross
multiplications on a common right half-plane.
