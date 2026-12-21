# Restriction of the matched character in geometric dual coordinates

In Waldspurger §2.7 the character on the Lie orbit is read by restricting
the endoscopic parameter. `Unramified.MatchedExpansion.DualCoordinates`
gives a geometric criterion for this restriction to agree with the
character on a `PinnedLieTarget`. It uses the projection and pairings
already present in the expansion's `OrbitExpansion.CharacterDiagram`.

The hypotheses specify a source torus realizing the stabilizer
coefficients, a morphism realizing the orbit transport, and coordinates
on the dual tori. The action in the source dual coordinates has to
realize Galois translates on each geometric cocharacter. The source
pairing on fixed points must give the cup product values
`HasTorusValue` after identifying the coefficients. The ambient
coordinates must carry the chosen element to the diagram parameter,
and restriction of every ambient point through the dual complex must
evaluate by the cocharacter map of the diagram.

`act` conjugates the action on the degree-one dual group to the
geometric coordinates. The lifting condition makes its invariant
points Galois fixed. `proj` composes the given projection with the
coordinate identification. Equivariance and vanishing on the image of
the differential follow by composition. `ClassPairing.pair_cycle`
evaluates the two class pairings on representatives. Applying the cup
product condition and `descendedTate_eq_iff` identifies their values,
so the original adjointness identity gives `natural` for `proj`.

The adjoint relation in the character diagram now computes the image
of the Weil cycle from the ambient point. Restriction in coordinates
gives `projected`, hence `transport`. Finally `pulls` applies the
restriction identity in the matched expansion and functoriality of the
torus pairing. Its conclusion is equality of the two characters after
pullback on locally constant cohomology.
