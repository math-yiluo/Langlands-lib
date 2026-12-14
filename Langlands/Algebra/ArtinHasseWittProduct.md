# Finite Artin–Hasse products of Witt vectors

For a prime $p$, a commutative ring $R$ with a ring homomorphism $a:\mathbb Z_p\to R$, and a $p$-typical Witt vector $x$, `Langlands.ArtinHasse.wittProduct` forms
$$P_m(x)=\prod_{i=0}^m E_p(x_i T^{p^i}),$$
where the coefficients of the Artin–Hasse series are mapped by $a$. The finite product has constant term one and commutes with change of coefficients.

This construction derives from `piece` in `ArtinHasseProjection` and the logarithmic derivative formula `series_ghost`. Taking the logarithmic derivative multiplied by $T$ turns the product into a sum. The term in degree $p^j$ for $j\le m$ is the Witt ghost component $\sum_{i=0}^j p^i x_i^{p^{j-i}}$. Degrees other than powers of $p$ give zero.

`coeff_wittProduct_add` proves equality of the coefficients of $P_m(x+y)$ and $P_m(x)P_m(y)$ through degree $m$. In characteristic zero domains this follows by `coeff_eq_of_ghost` and additivity of Witt ghost components, since $p^j\le m$ implies $j\le m$. Applying the domain result to two independent sequences of variables over $\mathbb Z_p$ and specializing by polynomial evaluation gives the result even in the presence of torsion.
