# Evaluating an fppf stack on a disjoint union

Let $F$ be a category-valued pseudofunctor on schemes over $S$ satisfying
fppf descent. Let $j_i:V_i\to T$ be a family of arrows over $S$ presenting
the underlying scheme of $T$ as the coproduct of the underlying $V_i$.
`Coproduct.restrict` evaluates an object or arrow of $F(T)$ on all the
components. `restrict_isEquivalence` proves that this functor to
$\prod_i F(V_i)$ is an equivalence, including for an empty family.

This construction applies Mathlib's `Pseudofunctor.DescentData` to the
cover supplied by `AlgebraicSpace.FppfCoproduct.covering`. It extends the
same argument for sheaf sections in `SpaceFiniteProductSections` to
categories. In particular, one may restrict a torsor or a torsor with
an equivariant map to the components of a disjoint union of discs.

For any two objects on an empty scheme, `emptyHom` constructs the unique
arrow between them by full faithfulness of descent for the empty cover.
On a nonempty test mapping compatibly to two components, disjointness
forces the indices to coincide. Monicity then forces the arrows to
coincide. Thus `transition` can use the identity after identifying the
pullbacks. The same two cases give the pullback and cocycle conditions
for `datum` and show that every family of arrows respects the
transitions. Forgetting the transitions is therefore fully faithful
and essentially surjective. Composing with descent proves the result.
