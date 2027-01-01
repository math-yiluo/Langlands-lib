# One ambient block for all the relative values

By central vanishing, admissibility of the smallest character implies
admissibility on the ambient group using the composite chart. It also
implies admissibility on every intermediate group using the inner charts
and the given unitarity there. `changeParabolicReduction` with
`adjacentTransport` supplies change of base for `faceGallery`.

Choose an open subgroup inside the ambient compact subgroup making the
ambient test bi-invariant. Intersect it with the ambient upper bounds of
`faceCompression` for the finitely many faces. Every finer open level
$K$ still gives bi-invariance. At this level `faceGallery` gives a dense
open set with a regular compression and alternatives based at every
other chamber, all with equal relative weights.

For each face take the inner bound supplied for this $K$. Choose a level
inside this bound and the inner compact subgroup making the specified
face test bi-invariant. Apply `faceGallery` in the inner system, keeping
just the regular compression at the inner base. This gives a dense open
set on which `faceCompression` computes the relative weight for any
regular ambient compression based over this inner base. Its value is
the inner weighted family on the specified test by `Compression.value_eq`.

Intersect the ambient set with all these inner sets. The intersection is
open and dense by finiteness. At each twist keep the original ambient
compression. For a given face take the chamber above its inner base from
`DescentFace.chambers`, then use the corresponding alternative from
`faceGallery`. The relative weight of the original compression equals
the one just computed for the alternative. This works for every face
with the original compression unchanged.
