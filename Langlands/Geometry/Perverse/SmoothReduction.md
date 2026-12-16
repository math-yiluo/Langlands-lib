# A single sheaf test for middle truncation

Both statements use the fields and coefficients of [the middle bounds](Basic.md). The field $F$ is finite or an algebraic closure of a finite field and $\ell$ is a prime different from its characteristic.

`SmoothOrthogonalityStatement` concerns an irreducible affine scheme $X$ smooth of relative dimension $d$ and of finite type over $F$. Let $M$ be a locally free module over the condensed $\overline{\mathbb Q}_\ell$ coefficient ring, so on a pro-étale cover it is finite free. The assertion is
$$
 \operatorname{Hom}(A,M[0])=0\qquad\text{whenever } A\in D^b_c(X)\text{ satisfies }\mathrm{le}(d-1).
$$
The Hom is in the ambient derived category and $M[0]$ places $M$ in ordinary degree zero. The source can be any bounded constructible complex with the indicated middle upper bound. In particular, its cohomology need not be lisse.

`SmoothReductionStatement` asserts that this vanishing implies `MiddleTruncationStatement` for all finite type schemes over the given fields. The sign of the dimension follows from the cohomological shift convention. A lisse sheaf in ordinary degree $q$ would have middle lower bound $q+d$, so for a cut at $n$ one wants ordinary truncation at $n-d$ on a smooth open with lisse cohomology. This internal reduction isolates the geometric vanishing needed for that construction. It leaves the vanishing itself as a hypothesis.
