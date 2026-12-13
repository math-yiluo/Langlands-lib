# Integral interpolation for a torsion generator

Let $R$ be an integrally closed domain with fraction field $K$. Suppose $x$
generates a finite product $\prod_i L_i$ of finite separable extensions of $K$
as a $K$-algebra and $x^m=1$ for an integer $m$ invertible in $R$.
`TorsionProductIntegralOrder` says that every tuple integral over $R$ in each
coordinate is the value of a single polynomial over $R$ at $x$.

This is the integral algebra calculation behind the centralizer restriction in
Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986),
Theorem 5.2, p. 212. In particular it applies to the coordinate projectors, so
any lattice stable under the generator is stable under those projections.

## Proof

`torsion_minpoly_pairwise_isCoprime` considers the minimal polynomials $f_i$
of $x_i$ over $R$. For distinct indices $i,j$, take a polynomial $p$ over $K$
whose values there are $0,1$. Over $K$ the two minimal polynomials divide
$p,1-p$ respectively. Hence their product divides $X^m-1$. The monic
minimal polynomials over $R$ map to those over $K$ by integral closedness,
and monic division brings the divisibility back to $R$. Since $X^m-1$ is
separable over $R$, the factors are comaximal over $R$.

Each $x_i$ generates its field. `powerBasisTorsionIntegralOrder` therefore
supplies a polynomial $p_i$ over $R$ taking the requested value at $x_i$.
For $g_i=\prod_{j\ne i} f_j$, choose $a_i f_i+b_i g_i=1$ by comaximality.
`torsionProductIntegralOrder` interpolates with $\sum_i p_i b_i g_i$.
