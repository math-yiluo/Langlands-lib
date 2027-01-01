# The rational covering lift at geometric torsion

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
p. 151 compares the fixed torus with the endoscopic torus through the
quotient. In §5.4, pp. 152–153, the resulting Lie parameter is used
at several twists with compatible pinnings. This module derives the
identification of the central summand and covering vector at a
surviving frame. Only the logarithm needs ordinary rational descent on
the frame torus.

Work in a compact family for a pinned geometric target over a
nonarchimedean local field of characteristic zero. Fix a surviving
index, its descent, the covering data, and aligned integral bases
on the lower Levi and its cover. Take Lie diagram data, the inner
identification with the upper group and a placement of the endoscopic
frame torus in the pinned connected centralizer of the torsion point.

`Transport` specifies the ambient root comparison of
`FrameAmbientTransport`, a realization of the actual fixed torus in the
lower pinned group, and a commuting cocharacter square for the projection
from the fixed torus to the quotient. The ambient comparison gives the
central extension of the covering projection using the rational lower
chamber. `norm` converts the square into character pairings.
`central` uses the matched roots and the actual covering projection
to place those central directions in the ambient center.

For `RegularTangent` at the given logarithm, `lower_mem` places the
actual lower vector in the stable toral class of the split coordinates.
The inverse differential of the norm projects back to the logarithm.
The character identity of the splitting and `DiagramShiftData.recover`
therefore compute every character differential of the fixed torus.

`Origin` retains a representative of the barred stable class, the rational
ambient central element, the Lie parameter assertion, and their relation
to the **prescribed** central summand and covering vector. Assuming the
barred derived cover is quasi-split, `exists_origin` takes the parameter
from `PinnedFrameTangent`. The Levi shift theorem transports its central
element and gives a bijection onto the lower stable class. The inner
class theorem identifies the domain of that bijection with the upper
stable class. The preimage of the lower vector thus gives a decomposition.
Ambient centrality and `FrameLeviCover.Shift.split_unique` identify both
parts with those already fixed by the frame.

`Origin.shifted` and `Origin.pinned` use these very vectors with identity
group isomorphisms. Integrality follows from the lower torus model. Given
the pinned Levi extension statement and simultaneous levels, `adjoints`
supplies the family at all twists. `exists_family` constructs the required
regular tangent from an original position, its orbit comparison, root
norms for the reference diagram, the twisted support formula and ambient
regularity. It uses the endoscopic bound from the root norms and the
twisted Levi model. With the same quasi-split, extension and level
hypotheses it yields the family, both rational chambers, basedness and
integrality. The two geometric comparisons are inputs to this construction.
