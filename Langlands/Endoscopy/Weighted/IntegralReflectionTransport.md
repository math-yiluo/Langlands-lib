# Lifting a root and its coroot together

For a split pinning $p$ and a subgroup $U$ of the rational points,
`KostantRootMaps.RootLift` at a root $i$ consists of a simple root $a$,
a representative $n\in U$ normalizing the pinned torus and its induced
automorphism $\sigma$. The character action by precomposition with
$\sigma^{-1}$ takes $\alpha_a$ to $\alpha_i$, and postcomposition by
$\sigma$ takes $\alpha_a^\vee$ to $\alpha_i^\vee$.

`KostantRootMaps.exists_rootLift` assumes that the Weyl points of all
simple Kostant pairs belong to $U$. Their normalizing property is
`KostantTransition.normalizes`. The action on characters is the reflection
formula. On cocharacters the proof expands the torus endomorphism
$1-\alpha_a^\vee\circ\alpha_a$ and uses the character–cocharacter pairing
to identify the coreflection. Induction on roots starts with the identity at
a simple root. To reflect the target by a simple reflection, multiply the
representative on the left by its Weyl point. To take the opposite root,
multiply on the right by the Weyl point for the source simple root. This
negates both the root and the coroot before applying the old automorphism.

`GeometricLie.latticeFixer` is the subgroup preserving the geometric Lie
lattice in both directions. Its elements preserve primitivity, by linearity
of the adjoint action. Conjugating a family of points by such an element
preserves `IntegralDirection` by subgroup closure.

For a primitive test pinning of an integral local Levi datum in
characteristic different from two, `Facet.TestPinning.exists_rootLift`
takes $U$ to be the inverse image of this fixer under `overField`.
The simple Weyl point is the product of the lower point at $-1$, upper
point at $1$ and lower point at $-1$. Each belongs to the fixer by
`TestPinning.integralDirections`. Thus every root admits a lift preserving
the lattice.
