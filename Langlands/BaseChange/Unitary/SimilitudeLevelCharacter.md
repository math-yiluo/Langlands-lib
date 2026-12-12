# Extending the absolute value to the Levi

This module derives the character twist used in the proof of Labesse, Duke Math. J. 61 (1990), Proposition 8, pp. 525–526. Its irreducibility results assume irreducibility for unitary unramified principal series in the smaller Levi.

## Real parameters

Let $d_y$ denote the diagonal order at a position $y=(w,i)$ on the torus lattice. Write $\bar y$ for the conjugate position with the index reversed. The similitude relation implies that $d_y+d_{\bar y}$ depends only on the component $w$. Call this sum $m_w$. The formula in `MatrixChart.exists_mu_eq_sum` is

$$ \mu(\chi)=\sum_{y=(w,i)} (\lambda_y/2+\kappa_w)d_y. $$

To prove it, subtract the terms with coefficient $\lambda_y/2$. When all $m_w$ vanish the conjugate orders are negatives of each other. Twice the lattice element is then the sum of the signed basis vectors with coefficients $d_y$, as checked by the injectivity of the orders. Hence the remainder vanishes on the kernel of $m$. It descends to the image and extends to the free group of component orders by injectivity of the additive group of real numbers. Writing the extension in coordinates, summing over indices and reindexing by conjugation gives the constants $\kappa_w$.

## Determinant character

In the refined Levi of `SimilitudeLevelLevi` the coefficients are constant on each block. `levelCharacter` exponentiates a weighted sum of valuations of the block determinants, taking the coefficient of the first position of each block. With the coefficients above and scale $\log q$, its absolute value on the torus agrees with that of $\chi$. Upper unitriangular matrices have determinant one on each block. On the compact level all the determinant orders vanish.

Restriction of normalized induction introduces a half-modulus ratio. The character from the parabolic radical accounts for this ratio by `SimilitudeLeviDecomposition`. For nested Levis the quotient of the two such characters gives the correction. These characters too are trivial on the requisite unipotent and compact subgroups. Removing the product twist leaves a unitary character. The twisting result of `PrincipalSeriesLeviRestriction` therefore yields irreducibility for the restricted inducing character under the unitary irreducibility hypothesis.
