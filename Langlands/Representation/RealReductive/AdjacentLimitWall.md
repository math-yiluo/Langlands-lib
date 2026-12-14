# Adjacent limits on a split Cartan

Fix a real root triple at a rank-one Cartan wall point $b$. On the compact inverse Cayley Cartan consider two limits of discrete series with common parameter $\lambda$ and positive systems $S\cup\{\beta\}$ and $S\cup\{-\beta\}$, with neither sign in $S$. Use the same compact logarithm $x$ of $b$ for both. The function `adjacentWallCoefficient` adds the two `symmetricSplitWallCoefficient` values for each split Weyl index.

For a connected group satisfying `IsConnectedRealPoints`, the theorem `adjacentLimitWall` gives the following local character identity. Let $\Theta_1,\Theta_2$ be local regular trace densities for the two limits, using the same Haar measure. Write $D$ for `splitWallDenominator`, $H$ for the split coroot and $L_w$ for the tangential restriction `wallOrbitWeight` of the transferred Weyl rate. For all $z$ sufficiently near zero in the root kernel and every $t>0$,

$$
 D(z,t)(\Theta_1+\Theta_2)(b\exp(z+tH))
 = \sum_w c_w\exp(L_w(z)),
$$

where $c_w$ is `adjacentWallCoefficient`. In particular the product on the left is independent of $t$.

The proof uses the split expansion `symmetricLimitWall` twice. Coroot transport expresses each normal exponent for an imaginary form as a positive multiple of its pairing with a fixed compact root. By dominance and strict dominance of twice the half sum, if the exponent at $\lambda$ is nonzero, its sign agrees with the sign at twice the half sum in either chamber. Hence the same terms are selected in the two formulas at this index. The symmetric denominator derivatives are opposite by `symmetricWallDerivative_flip`, so `adjacentWallCoefficient_eq_zero` gives cancellation. Evaluating the two expansion germs at their centers and adding leaves only exponents whose normal component vanishes. Restricting to the kernel preserves each such term.
