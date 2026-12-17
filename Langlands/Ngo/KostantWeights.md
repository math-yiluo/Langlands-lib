# Positive weights and polynomial inversion

This module gives the polynomial argument used for the affine slice in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, p. 9. The lemmas are algebraic consequences of weighted homogeneity. They make the argument independent of the size of the ground field.

## Constant minors

Let $q_i$ be weighted homogeneous of degrees $d_i$ in variables of positive weights $w_j$. Select a square array of partials with column variables $e(j)$ and suppose
$$
\sum_i d_i = \sum_j w_{e(j)}.
$$
An entry must vanish if its row degree is less than its column weight. In case of equality, differentiating leaves only monomials of weight zero, so the entry is the corresponding linear coefficient. In a nonzero summand of the determinant expansion the degree inequalities all hold. Their sums agree, so each is an equality. `det_partials` thus identifies the determinant with the constant given by the determinant of linear coefficients. Independently, `jacobian_homogeneous` computes the ordinary degree $\sum_i(d_i-1)$ of a homogeneous system's full Jacobian by the permutation expansion.

## Inverting the linear part

For a square system $p_i$ with invertible matrix of linear coefficients, `weighted_bijective` proves that substitution by $p$ is bijective. To recover a variable of weight $m$, take the corresponding row of the inverse matrix, retaining only the entries of row degree $m$ in the original system. The resulting linear combination of the $p_i$ agrees with the variable in linear degree. Their difference has weight $m$ and zero linear part. Each variable occurring in a nonlinear monomial of this weight has weight strictly below $m$, so strong induction puts the difference in the image. Recovering every variable proves surjectivity. Injectivity follows from stabilization of kernels of iterates in a Noetherian ring, via `Langlands.CommutativeAlgebra.FormallySmoothLocalCompletion.injective_of_surjective_endo`.

`bijective_of_partial_det` applies these arguments when the variables are in two blocks, with weights $w$ and $1$. It assumes the degree sum equals the sum of the first block's weights. Nonvanishing of the determinant of the first block of partials can be checked after any algebra homomorphism. The determinant is constant, and `partial_specialize` shows that setting the second block to zero commutes with the first partials. This gives the invertible linear part for the specialized system.

## Detecting weights

`homogeneous_scale` expands a polynomial in monomials and scales its inputs by powers of one element. Conversely `weighted_of_scale` tests the scaling identity on the universal variables over a polynomial ring in an extra variable $t$, using $t^s$ for any positive $s$. Comparing the coefficient of $t^{sd}$ recovers the component of weight $d$ and identifies it with the original polynomial.
