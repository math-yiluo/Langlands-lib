# Centralizer sections and the marked cameral fibre

This calculation for the rigidification of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§4.5.6–4.5.7, pp. 62–63, combines
`TorusEvaluation`, `RegularTorusChart` and `RigidifiedEvaluation`.
It reduces injectivity on sections to injectivity on regular functions.

Fix a parameter $a$ on a curve family. Suppose the group $J$ over the
coefficient scheme is separated. Assume that the inverse image of the
regular open is quasi-compact over the family and schematically dense.
Let $e$ evaluate sections in all toral and outer frames, agreeing with a
regular torus chart on the regular locus. On a flat surjective cover $V$
with a frame, `TorusEvaluation.characters` associates to a section of $J$
along $a$ its character values in $\Gamma(V,\mathcal O)^\times$.

`characters_injective` restricts equality of these values to the inverse
image of the regular open. There the chart is an equivalence on points.
The inverse image is schematically dense by flatness, so separatedness
extends equality to all of $V$. Flat surjectivity then detects equality
on the family.

For a marking $Z$ over the family, assume the map on global functions
from $V$ to its restriction over $Z$ is injective. If sections agree
on $Z$, the two pulled-back sections on the cover agree after restriction
by the pullback square. Naturality of evaluation gives equal restricted
character values. Injectivity on functions gives equality of the units
on $V$, and `characters_injective` finishes `restriction_injective`.

`split_restriction_injective` takes the fibre product of the cameral
cover and the outer splitting cover, using its tautological frame and
assuming both original covering maps are flat and surjective.
`marked_injective` applies this result to the test curve of the
rigidified Picard functor. The hypotheses on the regular open, evaluation
and functions in this last result refer to the specified test curve.
