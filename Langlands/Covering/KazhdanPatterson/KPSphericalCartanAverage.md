# From normalized left averages to spherical eigenvalues

`CoverSphericalModel.eigenvalue_eq_of_average` reduces the comparison underlying Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986), Proposition 3.6, to an equality of averages on the integral group $K$. The two models $M,N$ share a uniformizer of order one, $M$ has degree one, and the lifted integral group in $N$ is compact open. The spectral parameters must satisfy the respective central character conditions.

For a dominant tuple $b$ and a model of degree $n$, put $\mu_n=\mu(\varpi^{nb})$ for the upper half modulus (`cartanFactor`). The function `cartanIntegrand` at $k\in K$ sends $p\in K$ to

$$ f_\omega(\kappa(pk)t(b))/\mu_n. $$

Suppose a single complex linear functional on functions on $K$ takes the value one on the constant one and gives equal values for the two integrands at each $k$. Then the two normalized basis functions have equal eigenvalues. The functional may depend on the cell and the parameters.

Indeed `kpDiagonalHalfModulus_sq_pow` squares each root factor, applies `abv_uniformizer_zpow` and sums the positive-root differences, giving $\mu_n^2=q^{-n\deg b}$. For $n=N.n$, `relIndex_succ_smul` gives $[H_b:H_{nb}]=q^{(n-1)\deg b}$, so $\mu_n^2[H_b:H_{nb}]=\mu_1^2$. The quotient $K/H_{nb}$ embeds into the image of a compact set in a discrete quotient by `cartanEmbedding`.

Sum the assumed equality over this finite quotient. Linearity and `sum_sphericalVector_cartan` evaluate each side because the sum before averaging is constant in $p$. This gives $\Gamma_N/\mu_n=[H_b:H_{nb}]\Gamma_M/\mu_1$, where $\Gamma$ is `cartanSum`. Multiplying by $\mu_n^2$ yields precisely the eigenvalue equality by `sphericalEigenvalue_normalizedCartanFunction`.
