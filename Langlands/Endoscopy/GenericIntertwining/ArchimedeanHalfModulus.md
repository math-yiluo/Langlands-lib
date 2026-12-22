# Half-modulus and normalized smooth induction

For the normalization in AGIKMS §1.3, `halfModulus` is the positive square
root of the real modulus of conjugation on the nilradical. The convention
is the one in `NilradicalConjugationHaar.integral_nilradicalConj` for the
change of variables $n\mapsto z n z^{-1}$, where the integral of the
composite receives the reciprocal modulus.

`modulus_eq_abs_det` identifies the determinant on the Lie algebra of
the matrix contraction group with the one on the nilradical by matching
the two adjoint operators. `abs_nilradicalDet` takes the nonnegative
square root in `ParabolicPair.nilradicalDet_sq` for the whole inducing
subgroup. Restriction to the Levi and another positive square root give
`halfModulus_eq`, namely

$$
 \delta_P(z)^{1/2} = \exp\bigl(\rho_P(\operatorname{splitCoord}_P z)\bigr).
$$

This also proves multiplicativity and compatibility with a Weyl lift
transporting the positive radical and $\rho$ in the sense of `Carries`.

`smooth_covariance` expresses the right translation law of
`normalizedInductionSmooth` at $gzn$ for a full Levi element $z$ and a
nilradical element $n$. The inducing representation of $(zn)^{-1}$
contributes the inverse of the product of the half-modulus and the
spectral exponential, times the action of the inverse zero Levi part.
For a continuous point map to an affine algebraic Levi,
`smooth_covariance_height` evaluates this spectral exponential as the
exponential of the complex tensor pairing with $H_M$ using
`ArchimedeanHeight`.
