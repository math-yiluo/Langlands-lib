# Detecting an admissible type by separating maps

Let $G$ be a topological group, $\rho$ a smooth complex representation and
$\sigma$ an irreducible admissible complex representation.
`SmoothIsotypicSeparation` says that the images of maps $\sigma\to\rho$
span $\rho$ exactly when the maps $\rho\to\sigma$ jointly separate its
vectors. All maps here are algebraic intertwiners. The criterion includes
the zero representation. In applications requiring a nonzero intertwiner,
nonvanishing must be supplied separately.

This criterion combines `finiteDimensional_intertwiningMap_orbit` from
`Langlands.Representation.Smooth.SeparatingIntertwiners` with the restriction
of isotypic components in `Langlands.Representation.IsotypicRestriction`.
It allows one to detect a type at one finite place by maps into an isotypic
space, followed by maps from there to the irreducible type.

For the forward implication, the whole representation belongs to its
$\sigma$-isotypic component over the group algebra. Mathlib's
`IsIsotypicOfType.linearEquiv_finsupp` identifies that component with a direct
sum of copies of $\sigma$. Its coordinate maps separate points.

Conversely, fix a vector $x$ and its cyclic subrepresentation $C$. By
smoothness, an open subgroup fixes $x$. Evaluation at $x$ embeds
$\operatorname{Hom}_G(C,\sigma)$ into the finite-dimensional fixed space of
this subgroup. A basis of this Hom space therefore gives a map of $C$ into a
finite product of copies of $\sigma$. It is injective because every map
from $\rho$ to $\sigma$ restricts to a linear combination of these basis
maps. The coordinate inclusions span the product, so its isotypic component
is the entire product. Pulling that component back along the injection and
then using $C\hookrightarrow\rho$ places $x$ in the desired component.
