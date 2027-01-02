# The normalizer calculation on the ambient derived cover

`ParticularNormalizerStatement` states a geometric input to
`ParticularExtensionStatement`. The sources are Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.6.2,
pp. 380–381 for the coroots, and vol. 2, VII.5.2, pp. 815–816 for the
adjoint dual torus and the lift of the Weyl correction. The statement uses
the conventions of `DescentAmbientAction` and `DescentFoldCovers`.
It does not include the proof.

## Which cover and torus occur

Here $H$ denotes the pinned **ambient** neutral centralizer in its
quasi-split form and $G$ its simply connected derived cover. These are the
roles of $\bar G$ and $\bar G_{\mathrm{SC}}$ in VII.5.2. `Ambient P m`
requires the signed pairs of the placement $P$ to be exactly `prePair` on
the active orbits at $m$. This condition precedes the further root test at
a dual point. `X` gives the actual morphism of the derived cover and its
map on based torus coordinates.

The asserted equivalence $e$ identifies the full cocharacter lattice of
the cover torus with `Lattice m`. Its composite with the inclusion is
`P.via X`. This is the integral image calculation using
`DiagramDerivedCover.image`, `DiagramDerivedCover.injective` and the
injectivity of `P.push`. The placement identifies the generators, so no
saturation of the span is involved.

The conclusion supplies reductivity of the cover group and maximality of
the specified torus over the ground field. `choiceOfTorus` then gives the
argument of the dual model. For any such model $B$ and continuous Weil
projection $f$, the chart on the pullback L-group sends a character $s$
to the matrix of $s\circ e$. `ParticularExtension.Regular` records the
properties of this chart used to construct the ordinary extension. The
model is an input here. `Elliptic.dualModelStatement` gives existence for
a connected reductive group over a number field.

## Raw action

For a raw pair $q$ with $q.\mathrm{mu}=m$, let $U$ be its `AmbientAction`.
`Weyl U P X` asks for a Weyl element at each Galois element $\sigma$.
Writing $v=P.\mathrm{via}(X)$ and $\sigma_T$ for the rational torus action,
the condition on **forward** cocharacters is
$$
 v(w.\mathrm{coweightEquiv}(\sigma_T y))=U.\mathrm{fixed}(\sigma)(v(y)).
$$
Thus it can be checked on the original root system. It asks for no dual
matrices. The Weyl element acts on complex torus points by precomposition
with the inverse of this coweight equivalence, as in
`Elliptic.DualRealization.exists_dual_conj_of_weyl`. Combined with the
Galois lift of `IsDualEmbedding` it gives representatives in the same
chart for the raw action $\rho=U.\mathrm{gal}\circ f$. No multiplicative
choice of these representatives is asserted.

The last equivalence computes the fixed point test in this chart. By
`ParticularAdjoint.π_weight`, it is equality of the original dual character
on the two scaled coroot sums for $b$ and $\rho(w)b$, pushed through the
covering map. The placement, the Weyl comparison, this equality at the
chosen tag and the splitting correction at nonunit points remain separate
inputs to the full ordinary extension construction.
