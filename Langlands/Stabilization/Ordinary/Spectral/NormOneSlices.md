# Extending norm-one functions from their infinite slices

For the central test spaces in Arthur, *A stable trace formula I*, §3, pp. 38–39, a lifting argument needs an ambient smooth extension of a function on the norm-one group. This module derives a sufficient criterion from the positive split centre decomposition.

Let $B=G(\mathbb A_F)$ for a connected reductive group as in `Slices.extension`, smooth of relative dimension $d$, and let $H=G(\mathbb A_F)^1$. Denote the infinite and finite insertions by $j_\infty,j_f$. The condition `Slices` on $p:H\to\mathbb C$ consists of continuity and two requirements.

* There is an open subgroup $L$ of the finite adelic points with $j_f(L)\subseteq H$ that fixes $p$ on the right.
* For every $x\in H$ there is a plot-smooth function $\phi_x$ on the infinite group with $\phi_x(a)=p(j_\infty(a)x)$ whenever $j_\infty(a)\in H$.

Take the split component of the centre, reindex a splitting by a finite set, and use the injectivity and finite index of character restriction. This gives the continuous homomorphic retraction $r:B\to H$ removing the positive split coordinate. It preserves the finite component, hence $r(j_\infty(a))=j_\infty(u(a))$ for the smooth infinite projection $u$. Now $p\circ r$ is continuous and its slice at a finite point $b$ is $\phi_{r(j_f(b))}\circ u$. This is plot-smooth by `plotSmoothNormOneProjection`. The subgroup $L$ still works since $r$ fixes $H$. This proves `Slices.extension`, with the right level exhibited in the proof.

For a continuous central test on a closed height domain, `Slices.lift` applies the extension to its norm-one restriction and uses `lift_of_extension` with the given Haar measure on the central kernel. The result is a compactly supported adelic test with the prescribed central projection. The two slice requirements on the original restriction still need verification in applications.
