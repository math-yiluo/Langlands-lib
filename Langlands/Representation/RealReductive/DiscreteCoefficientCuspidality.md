# Cuspidality of inverse discrete-series coefficients

`discreteCoefficientCuspidality` proves that on an inner-type group with
$G={}^0G$, any two $K$-finite vectors $x,y$ of an irreducible discrete series
$\pi$ give the cusp form

$$g\longmapsto\langle x,\pi(g^{-1})y\rangle.$$

Wallach, *Real Reductive Groups I* (1988), §7.7.1, printed p. 259, uses the
Schwartz property and centre finiteness of discrete-series coefficients. The
cusp condition in §7.2.2, printed p. 233, requires vanishing for all left and
right translates. In `CuspidalCartanMoment` this condition includes integrability
for each choice of Haar measure on the nilradical subgroup.

The proof supplies `discreteCoefficientCuspidalityReduction` with the
square-integrable coefficient decay theorem for every Borel structure on
${}^0G$ and the centre-finite constant-term theorem for each parabolic pair.
Admissibility and the infinitesimal character in the reduction allow the decay
estimate to be applied to all mixed derivatives. For vanishing, the ordinary
coefficient used is $g\mapsto\langle y,\pi(g)x\rangle$. With the inner product
linear in the second variable, its conjugate is exactly the displayed function
by unitarity. Conjugation preserves both the integrability and the zero integral
of each translate. No normalization of the two vectors or of the Haar measures
is required.
