# Restriction to the relative lattice

Let $i:I\to G$ be a morphism of connected reductive groups over a number field.
Write $p:\pi_1(I)\to\pi_1(G)$ for its map on algebraic fundamental groups and
$R=\ker p$. This module compares the additive parameter quotient of
`ParameterLifts` with the character description of `Singular.RelativeCentre`.
All declarations below are in `Geometric.Descent.Parameter.Relative` within
`Langlands.Stabilization`.

`character` writes a point of the dual centre of $I$ as a multiplicative
character. `restriction` applies `Singular.project` to it, retaining additive
notation on the target group. Since a pullback along $p$ is trivial on $R$,
`projectClass` descends this restriction to the quotient by the image of the
dual centre of $G$.

Suppose $p$ is onto. The kernel of `restriction` is exactly this image
(`ker_restriction`). In fact the underlying integral linear map of a character
trivial on $R$ factors through $p$ by `LinearMap.liftOfSurjective`. Consequently
`projectClass_injective` gives an embedding of parameter classes. The pullback
itself is injective by `map_injective`.

The action on characters uses precomposition by the inverse Galois action.
Evaluating on lattice elements gives `character_fixed_iff` for any group
mapping into the absolute Galois group. The same calculation on $R$, together
with injectivity of the descended map, gives `projectClass_fixed_iff`. A projected
character is fixed precisely when each translate of the original point represents
the same class modulo the ambient centre. This argument only compares characters
with a geometric lift. It requires no extension theorem for arbitrary characters of $R$.
