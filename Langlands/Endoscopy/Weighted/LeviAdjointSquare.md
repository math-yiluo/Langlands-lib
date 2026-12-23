# The common integral model for a pinned covering Levi

The compact action in Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §5.4, p. 155 compares contributions over the same integral cells.
This module constructs the integral input to `LeviInducedCancellation`
from generic identifications and the torus model of the cells.

`CoveringLevi.AdjointDiagram` specifies a pinning of the ambient cover up
to isomorphism, a dominant standard face for the covering Levi, a pinned
adjoint map and a rational chamber. It requires containment of the maximal
torus defining the cells in the ambient pinned torus after transport.

`AdjointDiagram.exists_models` first applies `CoverPinnedModel` to the
composite of the ambient identification and the pinned adjoint projection.
The resulting common integral quotient has exactly this generic projection
from the cover. The factorization of the torus inclusion given by containment
is an isomorphism by maximality. Composing with the pinned torus isogeny
gives the generic map of the cell torus to the adjoint torus. Its integral
extension is the composite of the integral cell torus inclusion, the cover
map and the common quotient. Its relative image supplies `LiePinnedModel`,
so a finite unramified splitting stage can be chosen before any regular
class or alignment.

`Models.square` uses an alignment whose isomorphism on the covering Levi
is the restriction of the ambient identification. `Models.vanishes`
applies the resulting square when the chart field contains that stage.
Given a presentation on one twist, unit compact volumes, neutral roots
and nontrivial barred inertia, the common weighted Lie sum and every twist
contribution vanish. The transferred sum vanishes under the regular
comparison. All integrals use the original `IntegralFamily`.
