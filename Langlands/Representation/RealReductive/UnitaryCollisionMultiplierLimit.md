# Smooth invariant multipliers and the collision derivative

Harish-Chandra uses invariance of the exponential multiplier to cancel lower
order contributions to the positive-root derivative. [Harish-Chandra, *A
Formula for Semisimple Lie Groups*, Lemma 19](https://doi.org/10.2307/2372432)

`collisionDerivative_mul_spectrumInvariant_at_zero` applies this cancellation
to a smooth multiplier invariant under the reference stabilizer and a
function smooth at zero in translated angles. The proof
expands the diagonal of each multilinear Taylor coefficient in the coordinate
basis. Each term is a complex constant times an evaluation of a real
monomial. When its degree is below the positive-root derivative order,
`collisionDerivative_mul_polynomial_eq_zero_of_totalDegree_lt` annihilates the
term after multiplication by the invariant function.

The Taylor polynomial with degree below the derivative order has the same
lower derivatives as the function at zero. This uses symmetry of iterated
Fréchet derivatives for the factorial normalization. The product of the
Taylor remainder with the multiplier minus its value at zero has vanishing
collision derivative by the iterated product estimate. The constant
multiplier then gives the claimed scalar multiple of the collision derivative.

`tendsto_collisionDerivative_mul_spectrumInvariant` assumes convergence of the
collision derivative along a filter approaching zero, smoothness at the
approach points and boundedness there of the derivatives of strictly lower
order. Translate the function to each approach point. The difference of
the translated and original multipliers, after subtracting their difference
at zero, has value zero at zero. Its higher derivatives there tend to zero.
The iterated product estimate therefore bounds the error using only the
bounded lower derivatives. The derivative of the multiplied function tends
to the original limit times the multiplier at zero.

The corresponding lemmas with the reference point zero specialize these
conclusions to the full Weyl group.
