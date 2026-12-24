# A compact subgroup patch around some point of a closed set

Write $G$ for a finite-place component's locally compact Hausdorff totally disconnected group of points. Suppose $G$ and the image of the chosen central homomorphism $e$ are σ-compact. Let $X$ be nonempty and closed. Suppose that $X$ is covered by the orbits of a countable set $R$ under conjugation by $G$ and translation by $e(Z)$.

`BaireOrbitPatchStatement` gives $x\in X$, a compact open subgroup $K\subset G$ and an open neighbourhood $U$ of $x$ in $G$ with
$$
U\cap X\subset\{ e(z) k^{-1}xk \mid z\in Z,\ k\in K \}.
$$
No invariance of $X$ is needed for this conclusion. For invariant $X$, this supplies the neighbourhood hypothesis of `OpenOrbitImageStatement`.

The motivation is the role of finite collections of conjugacy classes in the invariant distributions of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.1(1), pp. 119–120, and in the ordinary Shalika term in Arthur, *A stable trace formula III*, §3, pp. 30–31. This topological step follows from the Baire category theorem applied to a countable compact cover. The countability of the orbit cover is assumed.
