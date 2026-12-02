# Compact points of a scheme with a projective embedding

`compactSpace_schemePointTopology_of_isHProjective` applies to an actual
H-projective scheme over an affine ring base and points valued in a locally
compact nontrivially normed field. Its topology is the Library's
`schemePointTopology` for the specified scalar action on that field.

The proof base changes the projective embedding to the field of values by
`IsHProjective.of_isPullback`. The resulting closed immersion induces a
closed embedding of point spaces by `isClosedEmbedding_schemeClosedPointMap`.
The ambient finite projective space of points is compact by
`normedProjectivePointCompactness_proof`. Compactness therefore descends to
its closed subspace and transfers back along the
`schemePointBaseChangeHomeomorph`.

`hProjectivePointHomeomorph` applies compactness to a continuous
equivalence from the actual points into a Hausdorff space. Continuity
from a compact space into a Hausdorff space gives a closed map, which
makes the inverse of the equivalence continuous.

The compactness argument specializes the projective case in Brian
Conrad, *Weil and Grothendieck approaches to adelic points*,
Proposition 4.4, printed p. 11 (PDF p. 11). The proof there reduces
to points over a locally compact field, where the closed immersion
into projective space gives properness on points. Literature ID
`conrad-2011-weil-grothendieck-adelic-points`, SHA-256
`fe4a9193aff4ef575665b40971f3da32f850a74d87b3f2d0fa28bba26b9cbabb`.
