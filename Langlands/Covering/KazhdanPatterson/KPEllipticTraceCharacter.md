# Small compact characters attached to elliptic elements

Let $q\in\mathrm{GL}_{m+1}(F)$ be regular elliptic over a nonarchimedean local field. Suppose $n$ is nonzero in $F$. In any neighborhood of the identity, `KPEllipticTraceCharacterStatement` gives a compact open subgroup $H$ of the Iwahori radical and a locally constant complex function $\eta$ on the general linear group with the following properties.

* On $H$ it is multiplicative and takes the value one at the identity.
* It takes the value one whenever $\operatorname{tr}(qg)=\operatorname{tr}(q)$.
* For each conjugate $N$ of the unipotent radical of a proper standard parabolic, some $g\in N\cap H$ has $\eta(g)^n\ne 1$.

## Proof

Let $R$ be the radical of the Iwahori order in the matrix algebra. It is a compact neighborhood of zero. By `kpEllipticTraceDirections` choose a nonzero $z$ so that in each such radical $N$ there is a line $1+sX$ with $X\in R$ and $\operatorname{tr}(qX)=z$. Scale a nontrivial locally constant additive character $\psi$ of $F$ so that $\psi(nz)\ne 1$.

For sufficiently small nonzero $t$, let $H$ consist of the matrices $1+tX$ with $X\in R$. Multiplication in these coordinates is $X+Y+tXY$. The radical conditions also hold for the inverse, by writing the inverse difference in terms of the original difference and the unscaled inverse difference in the Iwahori radical. This gives an open subgroup of the compact Iwahori radical. Compactness of $R$ allows one choice of $t$ such that $H$ lies in the prescribed neighborhood and $\psi(\operatorname{tr}(qtR))$ is identically one.

Define $\eta(g)=\psi(\operatorname{tr}(qt^{-1}(g-1)))$. The cross term in the product law contributes one, since $XY\in R$. The trace condition gives the second assertion directly, and $1+tX$ on each of the chosen lines proves the last assertion. The construction is internal and uses no restriction on the residue characteristic beyond $n$ being nonzero in the field.
