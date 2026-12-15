# A cyclic norm formula for the root-sum discriminant

Let $E/F$ be a cyclic extension of characteristic-zero fields of degree $d$, with generator $\sigma$ and a chosen $F$-basis. For $\gamma\in\mathrm{GL}_m(E)$ let $g$ be its restriction of scalars in that basis. If $g$ is regular elliptic, `EllipticStar.cyclicRootSumNorm` proves `EllipticStar.CyclicRootSumNorm`, the identity
\[
  2^{md}\det(g)R(g)^2 = N_{E/F}\left(\prod_{i=0}^{d-1}
  \operatorname{Res}(P_\gamma,P_{-\sigma^i\gamma})\right),
\]
where $P_A$ denotes the characteristic polynomial and $R$ is `kpRootSumDiscriminant`.

The identity separates the contributions of different conjugates to the sign in elliptic transfer. The diagonal terms in the product of all eigenvalue sums contribute $2^{md}\det(g)$, and each unordered pair of different indices occurs twice.

## Proof

`neg_resultant` identifies the left side with $\operatorname{Res}(P_g,P_{-g})$. In the power basis given by the class $x$ of the variable modulo $P_g$, the resultant is the norm of $P_{-g}(x)=(-1)^{md}P_g(-x)$. Apply both norm evaluations of `EllipticStar.root_norms` after separating the factor $2x$.

Over $E$, `charpoly_restrictionMatrixAlgHom` factors $P_g$ into the characteristic polynomials of the Galois conjugates of $\gamma$. By multiplicativity in the first argument and equivariance of the resultant, the resultant against any polynomial over $F$ becomes a norm from $E$. Finally factor $P_{-g}$ by the same restriction formula and use multiplicativity in the second argument inside this norm.
