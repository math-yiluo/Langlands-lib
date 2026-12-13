# Uniform comparison of coefficient norms

`CompactCompression.zeroCoefficient` fixes a continuous linear functional $\ell$ and sends a vector $x$ to $g\mapsto\ell(\pi(g)x)$ on the zero group. Write this function as $T x$.

Suppose the zero group is all of $G$, the representation is admissible and topologically irreducible, and $T x$ belongs to $L^p$ for every Harish-Chandra vector $x$ and every real $p>2$, with respect to an s-finite right-invariant measure. Under the topological and measure assumptions in `exists_lpNorm_le`, for any such $x\ne0$ and $y$ there exists $C$ independent of $p$ with
$$\|Ty\|_p\le C \|Tx\|_p.$$

This comparison is derived from cyclicity and the compact averaging results. The closure of the span of the orbit of $x$ is invariant and nonzero, hence the whole space. The image of this span under a continuous finite-rank operator is closed, hence contains the image of every vector (`exists_orbitSpan_image`).

Choose a left-finite continuous weight $a$ on the maximal compact subgroup such that its normalized Haar average $P$ in the representation fixes $y$, by `exists_average_eq_self`. Admissibility makes $P$ finite rank, with image in the Harish-Chandra space via `wordCompression`. Thus $y=Pz$ for some $z$ in the orbit span. For $z=\pi(b)x$, the coefficient $T(Pz)$ is the weighted average of the right translates by $kb$ of $Tx$. Apply `lpNorm_le_of_rightAverage` with constant $\|a\|_\infty$. Induction on the span, using homogeneity and the triangle inequality, gives a uniform constant for $z$.
