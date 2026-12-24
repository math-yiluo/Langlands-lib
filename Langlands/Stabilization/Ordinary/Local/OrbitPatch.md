# The image of tests on one compact subgroup orbit modulo the centre

Work on one component at a finite place with continuous group operations. Write $G$ for its group of points and $e$ for the chosen central homomorphism. For a subgroup $K$ and a point $x$, `orbitPatchSet` is the set
$$
D=\{e(z)k^{-1}xk\mid z\in Z,\ k\in K\}.
$$
The central image need not be compact.

In `OrbitPatchStatement`, $K$ is compact and $X\subset G$ is invariant under conjugation by $K$. Let $q$ be a complex linear map on the component tests that is invariant under $K$ and kills tests vanishing on $X$. Then there is a vector $w$ such that $q(f)$ is a scalar multiple of $w$ for every test vanishing on $X\setminus D$. The vector may be zero. No openness of $D$ or membership of $x$ in $X$ is required.

This local step in the analysis of invariant distributions on conjugacy classes is motivated by Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.1(1), pp. 119–120, and the ordinary Shalika term of Arthur, *A stable trace formula III*, §3, pp. 30–31. The bound comes from compact averaging and central equivariance, which reduce the restriction of the averaged test on $D$ to one value. Applying the bound on an entire conjugacy class additionally requires control of the cover by such sets.
