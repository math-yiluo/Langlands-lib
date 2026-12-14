# Whittaker averaging on a principal congruence subgroup

`kpPrincipalWhittakerBound` proves `KPPrincipalWhittakerBoundStatement`. This derives the input eigenvector of `kpPrincipalOrbitBound` by triangular factorization and finite averaging.

Let $O$ be a commutative local domain, $s$ a nonunit dividing $t\ne 0$, and $K(s)$ the principal congruence subgroup of size $d=r+1$ at level $s$. Suppose the image $I$ of $(s)$ in $R=O/(t)$ is finite. Given a primitive additive character $\psi:R\to\mathbb C^\times$, let
$$
\chi(1+tX)=\psi\left(\sum_{i=1}^{d-1}\overline X_{i,i+1}\right).
$$
The reduction of $X$ is additive under multiplication of group elements. `trace_shift` identifies the sum with the trace against the lower shift, so this is the character `PrincipalLayer.whittaker` of $K(t)$.

Take a complex representation $\rho$ of $K(s)$ with finite dimensional $K(t^2)$-fixed space. Assume a vector $v$ has finite $K(t)$-orbit and is fixed by all lower triangular elements of $K(t)$. Suppose a linear form $\ell$ is nonzero on $v$ and transforms by $\chi$ on the upper unitriangular elements of $K(t)$. Then
$$
\dim \rho^{K(t^2)}\ge |I|^{d(d-1)}.
$$

## Proof

For $x\in K(t)$, `PrincipalLayer.clear` constructs an upper unitriangular $u\in K(t)$ such that $ux$ is lower triangular. To construct row $i$ of $u$, replace the columns of $x$ through $i$ by the corresponding identity columns, invert the resulting matrix and take its row $i$. The modified matrices remain congruent to one and are invertible by locality. The unchanged identity columns force the desired entries of $u$ on and below the diagonal. In columns beyond $i$ the product row is zero by the inverse identity.

Since $ux$ fixes $v$ and $\chi(ux)=1$, equivariance under $u$ gives $\ell(\rho(x)v)=\chi(x)\ell(v)$. The orbit of $v$ under the restriction twisted by $\chi^{-1}$ is finite because the twisting factor is determined by the value of $\ell$ on the original orbit. Its mean has the same nonzero value under $\ell$ and is invariant for the twisted action. This supplies the eigenvector. Primitivity gives the separation of scalar multiples required by the orbit bound.
