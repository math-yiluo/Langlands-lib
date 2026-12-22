# Orbital matching under a change of determinant twist

Fix $G=\mathrm{GL}_r(F)$, a central cocycle $\kappa$ with coefficients in
$\mu_n(F)$, and a bimultiplicative pairing $H$ on $F^\times$ with the
same target. Write $E_c$ for the extension given by multiplying $\kappa$
by $H(\det x,\det y)^c$. This is an internal consequence of the corrected
star formula in `KPStarBlockCompatibilityProof`, the local splitting
topology, and the rank-two theorem `kpRankTwoNormalizedTransfer`.

## Coordinates and splitting

`kpTwistCoordinates` is the bijection from $E_c$ to $E_d$ preserving both
the coefficient and the underlying matrix. In general the multiplication
law changes. The lemma `mul_of_power` proves the multiplicative formula
on $xy$ whenever $\det y$ is an $n$th power, since the twist factor is
then one.

Over a nonarchimedean local field with $n\ne 0$ in $F$, `exists_split`
starts with a splitting on the first extension. Intersect its base with
the open subgroup of matrices of power determinant and transport the lift
on this intersection. The power map is open at one, so the central kernel
of exponent dividing $n$ gives the required local conjugation property.
The image of the neighborhood filter of this open subgroup under each
lift is the identity neighborhood filter of its extension. For every $x$,
the formula for $xy$ above carries its translate by $x$ to the translate
by the image of $x$. Thus the coordinate bijection is a homeomorphism
for these splitting topologies.

## Transfer

Assume characteristic zero. The lemma `star` uses the first-coordinate
formula `BlockStar.star_block_left`. The correction cancels the factor
$H(\det x,\det x)^{c\binom n2}$ from the power of the section. The
remaining sign and coefficient product are independent of $c$, and the
matrix coordinate is $x^n$ on both sides.

`HasKPDetPowerTransfer.changeTwist` assumes transfer at $d$ for every
choice of splitting there. Pull an anti-genuine Schwartz–Bruhat test on
$E_c$ back to $E_d$ by the inverse homeomorphism. The coefficient action
and the determinant condition are preserved. Take its matching ordinary
test. At each conjugate in the covering orbital integral, use conjugation
equivariance to write the element as the star of the conjugated matrix.
The coordinate formula identifies the two integrands, hence the same
ordinary test works at $c$ for every required quotient measure.

In rank two with Steinberg data and the inverse Hilbert pairing,
`HasKPDetPowerTransfer.rankTwo` uses the orbital conclusion of
`kpRankTwoNormalizedTransfer` at $d=0$. It works for every $c$ and both
parities of $n$. The finite-place cocycles have precisely these data,
so `HasSwitchingTransfer.rankTwo` and `HasExceptionalTransfer.rankTwo`
supply the corresponding local hypotheses for the global comparisons.
