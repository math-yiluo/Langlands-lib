# Twisting on the full adjoint quotient of an outer form

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2, p. 31,
uses the equivariant comparison of §2.1 to let regular centralizer torsors
act on the adjoint quotient. `TwistedCentralizerActionStatement` gives the
construction on objects over every parameter for a toral and a pinned group
twist with a `KostantPair`, under `GoodCharacteristic`.

There is a split comparison canonical over the regular open and a comparison
on the twist agreeing with it in every frame. The latter is equivariant and
satisfies `ActsOnQuotient`. Given a parameter, a torsor for its section group
and an adjoint quotient object with this parameter, `SectionTorsorTwist`
provides a new object with the same parameter and the balanced product map.
The comparison works for all choices at once.

The image in the Lie scheme of the new equivariant map equals the original
image as a set of points. This additional consequence of descent preserves
factorization through any given open, in particular the regular locus.
The statement concerns objects. The general morphism and constraint laws
are formulated separately in `SectionTorsorTwistMap`, `SectionTwistConstraints`
and `SectionTwistCoherence`.
