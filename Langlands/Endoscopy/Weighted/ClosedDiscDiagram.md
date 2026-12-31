# Adelic frame diagram for a geometric curve

Let $X$ be integral, topologically Noetherian, smooth of relative dimension
one and separated over an algebraically closed field $k$. Choose local
coordinates at all points. `closedDiagram` is a `FrameDiagram` over the
family at the test $k$ over itself, indexed by closed points of $X$.
It uses the generic test, the full discs, the punctures, and the maps
`punctureGeneric` and `DiscLoop.inclusion`.

Each field map is an epimorphism. The family is integral by the projection
isomorphism. The generic test is the spectrum of its function field, so
it is reduced and has one point. The puncture has a point since its
coefficient ring at a closed point is a field by `closedDiscField`.
Thus the field map is surjective, and `over_epi_of_surjective` applies.
The curve has a closed point by the Jacobson property over a field.
Cancelling the field map there proves injectivity of the diagonal for
any group scheme over the family.

For a target locally of finite type over the family, `cofinite_extension`
shows that a generic section extends to all but finitely many full discs.
Spread it to the complement of finitely many marks with `exists_spreadAway`.
Each unmarked disc factors through that open via `discAway`. The two maps
from its puncture to the open agree by monicity.

For a group scheme $H$ locally of finite type over the family this
constructs `closedDiagram.principal`, the diagonal homomorphism from
rational points to the restricted group of puncture sections.
`principal_injective` and `readPrincipal` identify its image with the
group of rational points. `principal_read` recovers the original adele.
