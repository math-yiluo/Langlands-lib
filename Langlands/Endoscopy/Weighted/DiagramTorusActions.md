# Galois actions on the fixed torus and quotient of the diagram

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3,
pp. 147–151, uses a rational diagram and identifications over the
separable closure to compare the fixed torus and the quotient. Here the
action on the original cocharacter lattice is transported from the
rational torus in the diagram. This allows a common lift when comparing
the pinned actions in `DiagramCoverTori.Compatible`.

For a pinned group, `DiagramPinned.actualAction` recovers the ordinary
Galois action on the torus by multiplying the star action on the left
by the inverse of the Weyl element used to make it based. The forward
action on cocharacters is `coweightEquiv.symm`. This cancels the
inverse Galois element in the definition of `coweightEquiv`.
`comparedAction` takes a `DiagramStarComparison` and transports the
Weyl correction to the second pinning. The root and coroot identities
of the comparison give a lift by `DiagramParabolicDirection.extend_weyl`.
Commutativity with the two star actions then identifies the corrected
action in the second pinning with the ordinary action in the first.

For an unramified diagram `Q` and reference coordinates `C`,
`C.original Q` uses the torus identification `Q.pair.c` followed by
the inverse of `C.source`. The defining diagram square gives
`projection_original` by taking the identity as the initial arrow in
`square_aux`. Composition of cocharacter maps gives `fixed_original`
using the inclusion `Q.torus.w`. Conjugating the ordinary Galois action
on `Q.pair.S` by `C.original Q` gives `originalAction`.
`originalAction_fixed` and `originalAction_projection` now follow
from naturality for the two rational arrows `Q.torus.w` and `Q.pair.π`.
The latter formula is evaluated on the image of any cocharacter of
`Q.pair.S` under `C.original Q`, which is an equivalence.
