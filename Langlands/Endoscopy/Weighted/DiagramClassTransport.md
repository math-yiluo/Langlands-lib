# Transport of the rational Lie classes between integral twists

This is a group and Lie action calculation for the comparison in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–153. It works on the transported Lie classes in the original group, before passing to the smaller Levi and its simply connected cover.

For two transporters $y,z$, `DiagramClassTransport` records an element $g$ with $z^{-1}gy\in N$ and $(\sigma g)^{-1}g$ central for each Galois element $\sigma$. Here $N$ is the original geometric neutral subgroup. `HyperspecialTwistData.Rebase.transport` takes $g=zy^{-1}d$ from the integral comparison based at $y$. The correction $d$ belongs to $yNy^{-1}$, so the first condition follows. The central cocycle condition comes from `DiagramIntegralTwist.central`.

* `group_iff` identifies rational membership under conjugation by $g$ when the rational map has image the fixed subgroup. Centrality gives equivariance of conjugation. Inside $N$, the two membership tests are conjugate by $z^{-1}gy$.
* `class_iff` identifies membership in the rational parts of the transported geometric orbits. This uses compatibility of the two actions and triviality of the central action on Lie vectors. Multiplication by $z^{-1}gy$ and its inverse provides the two orbit inclusions.
* `carry` applies these tests to an arbitrary complete system of representatives at $y$. Acting by $g$ preserves injectivity. Pulling a vector back along the action proves coverage, and pulling a conjugator back proves separation. In particular an empty source forces an empty target.
