# Relative Haar modulus for isometry groups

`IsometryModulusStatement` is an intermediate step toward the orbital
homogeneity in AGIKMS (arXiv:2410.13504v3, Appendix D.3, pp. 183–184).
It supplies the local volume and compatibility hypotheses of
`RadicalModulusStatement` for an isometry group.

Work over a characteristic zero nonarchimedean local field $F$ with a
nontrivial norm inducing its topology. Let $A$ be a finite-dimensional
normed $F$-algebra and $V$ a finite-dimensional ultrametric normed
$F$-space. Suppose the second countable locally compact Hausdorff group
$G$ with its Borel structure acts linearly on $V$. Let $b$ be a unit of
$A$ and $\sigma$ an additive map on $A$ preserving one and reversing
multiplication. Assume a multiplicative topological embedding $\rho$ of
$G$ into $A$ and a linear injection $i:V\to A$ such that

* near the identity the image of $\rho$ is given by $\sigma(z)bz=b$,
* the image of $i$ is given by $\sigma(y)b+by=0$, and
* $i(g\cdot v)\rho(g)=\rho(g)i(v)$.

Fix $x\in V$. Let $\omega$ be a $G$-invariant trilinear form for which
$\omega(x,-,-)$ is alternating with radical $K$ consisting precisely of
those $y$ for which $i(y)$ commutes with $i(x)$. Assume that for every
$t\in F^\times$ some $u\in G$ sends $x$ to $t^2 x$.

Then `OrbitModulus F G x` holds in degree $\dim_F(V/K)$. In particular
one may choose such $u$ so that the Haar character of conjugation on the
stabilizer divided by that on $G$ is the additive scaling character of
$t$ on $F$ raised to this degree. The square conjugators and trilinear
form must be supplied separately.
