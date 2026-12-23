# Matched expansions and character transport for a covering Levi

In Waldspurger §5.4, (5)–(6), the rational Levi refinement at each
surviving twist comes with a matched expansion. Here the
[matched pinning](MatchedPinning.md) uses the roots of a covering Levi.
The [root comparison](../DiagramLeviRoots.md) includes every symmetric
root of the ambient system.

`CoveringLevi.MatchedExpansion` records the lifts of the group elements,
source and target origins, the character diagram and the parameter of
the source extension. Its map `f` realizes the Lie vectors equivariantly.
The projection to the adjoint space respects the action, the centralizer
and the base pinning. The field `pin` specifies the factor at that pinning.

For a transport to the [pinned Lie target](PinnedLieTarget.md),
`PinnedLieTarget.image` sends a geometric cocharacter through the torus
morphism and reads it in the target lattice using the splitting.
`PinnedLieTarget.CharacterTransport` requires that the morphism realize
the stabilizer map and that the dual projection respect the pairings.
Its parameter identity evaluates the projected Weil cycle on a
cocharacter by the diagram parameter on its image.
