# Lifting Weyl elements in a pinned norm chart

`pinnedWeyl` proves `PinnedWeylStatement`, the reflection criterion
motivated by the fixed Weyl group in Mœglin and Waldspurger, vol. 1,
I.1.5, p. 9.

For a source Weyl element $v$ commuting with the pinned permutation on
roots, take the pinned representative of its root permutation. The formula
`SplitPinning.Iso.pinnedWeylRepresentative_map` shows that the representative
is fixed. To identify its action on the full character lattice, use
`GroupScheme.weylGroup` to choose a normalizer point acting by $v$. It
induces the same permutation on roots, so the quotient of the two points
centralizes the torus and acts trivially on all characters. This also
handles central directions beyond the span of the roots.

Induction on the target Weyl group now extends the hypothesized lifts
of the reflections to every element. The identity lifts to the identity,
and the product of two fixed representatives is fixed and intertwines
the product of the corresponding character actions.

For the norm chart, the two conjugation inclusions in `WeylCompatibility`
make the target point a normalizer point by
`Geometry.Building.mem_normalizerPoints_of_conj`. Lift its Weyl action as
above. Characters separate morphisms into the split target torus, so the
intertwining on characters gives a commutative square of the two inverse
normalizing automorphisms with the torus map. These inverses act on
points by $t\mapsto n^{-1}tn$. Apply the square to each source torus
point. Finally, fixedness under the pinned automorphism at the origin is
exactly the twisted stabilizer equation there.
