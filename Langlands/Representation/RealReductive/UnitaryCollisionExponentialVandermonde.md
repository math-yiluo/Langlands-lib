# Exponential Vandermonde factors at an arbitrary collision point

`vandermonde_add_eq_unitaryCollisionExponential` factors the group
Vandermonde in angles translated by a torus reference point. Each
collision root gives a linear difference of the translated angles times
the imaginary unit. The reference factor contributes the common
eigenvalue for each collision root and the reference difference for each
separated root. This reference factor is nonzero.

The remaining multiplier is smooth with value one at the origin.
On collision roots it is the half-sum circle phase times the sinc of the
half-difference. On separated roots it is the ratio of the moving
difference to the corresponding reference difference. Swapping the two
coordinates preserves each ratio, and the sinc factor is even. Therefore
permuting coordinates with the same reference eigenvalue reindexes the
unordered pairs and preserves the multiplier.

The factorization gives equality of the regular locus in translated
angles and the regular locus of the linear collision Vandermonde near
the origin. At the reference point, divide the group Vandermonde
by the smooth multiplier using its inverse germ. The collision derivative
product rule leaves the derivative of the Vandermonde multiplied by
the inverse multiplier at zero, which is one. Translation then identifies
this derivative with the collision derivative of the linear factor at
zero multiplied by the nonzero reference factor. The linear factor and
its smooth exponential multiplier are the local Weyl denominator factors
in the exponential-coordinate argument. [Harish-Chandra, *A Formula for
Semisimple Lie Groups*, Lemma 19](https://doi.org/10.2307/2372432)
