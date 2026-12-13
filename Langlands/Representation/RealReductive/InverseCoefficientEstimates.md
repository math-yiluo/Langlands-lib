# Inverse coefficients and their mixed derivatives on the zero group

`RealReductiveGroup.inverseCoefficient` is the function
$F_{x,y}(g)=\langle x,\pi(g^{-1})y\rangle$ on ${}^0G$. The inner product is
linear in the second variable. For $x=y$ multiplication by the formal degree
recovers `normalizedInverseCoefficient` by definition. Unitarity on the zero
group gives

$$F_{x,y}(g)=\langle\pi(g)x,y\rangle
=\overline{\langle y,\pi(g)x\rangle}.$$

This is the inverse convention for the matrix coefficients of Wallach,
*Real Reductive Groups I* (1988), §7.7.1, printed p. 259. The estimates here
adapt the mixed derivative argument of `InverseCoefficientSchwartz` to two
vectors in the Harish-Chandra space, without normalizing either vector.

For inner type, a direction on the zero group gives an ambient direction
$Y$ by `zeroLieInclusion`. The right-invariant derivative uses the path
$\exp(tY)g$. Inverting the product places $\exp(-tY)$ on the right, so the
derivative replaces $y$ by $d\pi(-Y)y$. For the left-invariant derivative
use the conjugate formula on $g\exp(tY)$. Differentiation commutes with the
real-linear map of complex conjugation and replaces $x$ by $d\pi(Y)x$.
Both operations preserve the Harish-Chandra space. Induction on the two words
therefore proves `mixedInvariantDerivative_inverseCoefficient`.

In `schwartzSpace_inverseCoefficient_of_decay` smoothness follows by restricting
the conjugate of the smooth ordinary coefficient. Each derivative has the norm
of an ordinary coefficient of two Harish-Chandra vectors, in reverse order.
The assumed order-zero seminorm bounds for all such ordinary coefficients
thus give every mixed Schwartz seminorm bound at the same Iwasawa coordinates.
