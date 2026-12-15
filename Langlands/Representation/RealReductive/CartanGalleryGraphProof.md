# Realizing the gallery determinant on a polynomial graph

For each initially positive root vector $e$, `positiveAdjointExp` writes the adjoint exponential of $ze$ as a finite sum of powers of $z\operatorname{ad}(e)$. Thus it is polynomial in real coordinates and complex $C^1$. Negating the argument or multiplying by a fixed endomorphism preserves both properties, giving the required multipliers on either branch.

`cartanGalleryGraph` uses `polynomialReciprocalGraph` with the affine functional obtained by expanding the coroot formula for the parameter. Induction identifies the partial products with the gallery run. The argument equations in the run then say exactly that the residual vanishes.

Differentiate the complex local section to lift initial variations to the kernel of the residual derivative. This lift is unique there by injectivity in the argument variables. Composing with the parameter derivative gives the complex-linear map $J$. Restricting scalars gives the assertions about real differentials. On the ordered positive root directions the lifted product variations satisfy the initial value, parameter formula and propagation conditions of `cartanGalleryJacobian`. Applying it gives all three determinant conclusions.
