# Cover alignment and ordinary local rows

For `OrdinaryContext.RowModels` in characteristic zero, the ambient local
model and the transfer factor splitting use different pinnings and may use
different coefficient fields. `projection` chooses a `PinnedProjection`
using the specified isomorphism from the separable closure to the
algebraic closure of the ordinary context. This choice is common to all
parameters.

`alignment` takes its conjugating point and corrected representatives.
The projection formula follows from `correction_points`. The source
splitting is rational by the ordinary context, the ambient model preserves
its pinning, and the local Lie family has invariant integer scalings.
Thus `PinnedProjection.galois` and `PinnedProjection.central` give the
Galois action on the indices and the centrality of the projected discrepancy.
`alignment_pairing` follows from preservation of the Cartan integers by
the underlying root point map.

For character lattice rank at most $n$ and residue characteristic greater
than `ordinaryRegularBound n`, `classParameters` applies the comparison of
`OrdinaryRegularBase` with this alignment. It assumes ordinary geometry,
trivial twist and cocycle, and absolute normalization at integral image
points with discriminant factor one. The comparison identifies the stable
classes and the individual transfer factors.

`rows` then applies `ordinaryRows_of_classParameters` to the two given
kernels and hyperspecial lattice indicators. Under the integral mass and
corresponding measures hypotheses, each row has a common parameter and
one positive scalar for both systems of orbital integrals. The comparison
holds for every choice of orbit representatives. This construction uses
no ellipticity hypothesis.
