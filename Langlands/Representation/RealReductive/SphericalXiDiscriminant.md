# Growth of the spherical function times the Weyl discriminant factor

`HasCartanPolynomialBoundOn R f s` means that $f(g)\le C(1+\sigma(g))^m$ on $s$, for some nonnegative real $C$ and natural number $m$, with $\sigma$ the Cartan length. This form of polynomial upper bound is useful for retaining the same weights under restrictions to different subsets of the group.

`IwasawaCoordinates.sphericalXi_discriminant` proves this bound for
$$
 g\longmapsto |D(g)|^{1/2}\Xi_d(g)
$$
on the norm-one group, for every choice $d$ of Iwasawa coordinates. Here $D$ is the Weyl discriminant. The argument combines the chamber estimate for $\Xi_d$ with a direct estimate of the characteristic polynomial of $\operatorname{Ad}(g)-1$.

For a real matrix whose column $j$ has all entries bounded in absolute value by $w_j\ge 1$, any fixed characteristic coefficient is bounded in absolute value by a constant times $\prod_j w_j$. Indeed, `Matrix.charpoly_coeff_eq_sum_minors` expresses the coefficient up to sign as a sum of principal minors. Each permutation term uses at most one entry from each column. Degrees beyond the matrix size give zero.

By `weylDiscriminant_eq_coeff_adjointDifference_at_rank`, this applies to $D$. Suppose $\operatorname{Ad}(a)$ is diagonal with entries $s_j$ in a fixed basis. The matrix entries of $\operatorname{Ad}(k)$ in this basis are uniformly bounded on the maximal compact subgroup by continuity and compactness. Thus the columns of $\operatorname{Ad}(ka)-1$ admit bounds $B\max(1,|s_j|)$ with a common constant $B\ge 1$.

Use `positiveRootBasis` on the nilpotent space, extend by a basis of the zero eigenspace of the defining direction, and adjoin the images of the positive root vectors under the algebra involution. The sum is direct by the disjointness of the positive and nonpositive eigenspaces and the involution exchanging the two signs. It spans by `iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top`. Regularity of the direction makes the zero eigenspace centralize the split space. For $a=\exp H$ in the closed positive chamber, the diagonal entries in this basis are $e^{\alpha_i(H)},1,e^{-\alpha_i(H)}$ with the roots counted with multiplicity. Therefore
$$
 |D(ka)|\le C\exp\Big(\sum_i\alpha_i(H)\Big)=C\exp(2\rho(H)).
$$

Finally `positiveCartanChamber` gives $g=k_1ak_2$. Conjugate by $k_2$ for the discriminant and use bi-invariance for $\Xi_d$ and Cartan length. The square root of the exponential in the last bound cancels the factor $e^{-\rho(H)}$ in `sphericalXiChamberPolynomialBound`, leaving the asserted polynomial.
