# An invariant image on a finite union of orbits

Consider one finite-place component with group of points $G$ and chosen central homomorphism $e$. Assume $G$ is a locally compact Hausdorff totally disconnected topological group and both $G$ and $e(Z)$ are σ-compact. Let $X$ be closed in $G$ and invariant under conjugation and translation by $e(Z)$. Suppose that a finite set $R$ satisfies
$$
X\subset\bigcup_{r\in R}\{e(z)y^{-1}r y\mid z\in Z,\ y\in G\}.
$$
Let $q$ be a conjugation-invariant complex linear map on the component tests and suppose $q(f)=0$ for all tests vanishing on $X$.

`FiniteOrbitImageStatement` asserts that the range of $q$ is finite-dimensional over $\mathbf C$ with dimension at most $|R|$. The representatives need not be distinct modulo conjugation and central translation. Some orbits may contribute nothing, so the bound asserts no equality.

This is the orbit-counting step for a local test quotient as in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.1(1), pp. 119–120, motivated by the ordinary Shalika term in Arthur, *A stable trace formula III*, §3, pp. 30–31. It combines the existence of a relatively open patch with a one-dimensional bound on each successively removed orbit. An application to trace parameters must still show the finite orbit cover for the relevant full fibers and that the germ map depends only on those fibers.
