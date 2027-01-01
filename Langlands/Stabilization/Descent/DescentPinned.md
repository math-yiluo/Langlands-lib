# The modified Galois action on geometric centralizer points

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.2, p. 814, prescribe the action on a connected centralizer
by requiring preservation of a pinning and prescribing the torus action.
They then extend to the stable group. `DescentPinnedStatement` gives a
pointwise construction from a positive parameter $p=(\mu,\omega)$ and a
geometric representative $q$ of $\mu$. It needs no global rational
representative in the original twisted space.

The model is a split pinned group $H$ over the algebraic closure with a
group isomorphism $e$ from its points to the connected centralizer points.
`Torus` identifies the image of the pinned torus with the intersection
with the ambient torus. The points $x_i$ indexed by the simple roots
satisfy `DescentSimple.Marks`, which specifies their torus stabilizers and
separates their orbits. `Orbits` requires every based lift of $\omega(\sigma)$
to carry these orbits to one another under Galois transport and conjugation,
in the sense that it sends each $e(x_i)$ into the orbit indexed by $w(i)$
for some permutation $w$ common to all $i$.

The inputs `DescentBasedStatement`, `DescentSimpleStatement` and
`DescentExtensionStatement` give the initial lifts and their defects,
simultaneous normalization, and extension to the stable group. Under
these inputs `Actions` gives locally constant choices $n_\sigma$ of based
lifts for which $g\mapsto n_\sigma\sigma(g)n_\sigma^{-1}$ permutes the
marked points themselves. The label permutations and the induced maps on
the connected and stable groups are actions. Both group actions have
locally constant orbits. They agree on toral elements with transport by
any based lift, and everywhere with transport by any lift permuting the
marks. Such a lift also induces the prescribed label permutation.

This formulation concerns geometric points. It leaves the construction
of the split model, the realization of the marks in the simple root groups,
the orbit hypothesis and scheme descent separate. It asserts no cocycle
identity for the chosen lifts in the ambient group.
