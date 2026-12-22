# Density on the endoscopic space and restriction to Levi charts

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.8, pp. 11–12, I.2.4, pp. 34–35 and I.3.3, p. 60, describe
matching by geometric classes and testing transfer on source-regular rows.
The following density input and reduction separate this geometric question
from auxiliary lifting and restriction to Levis.

## Geometric input

`NormDensityStatement` concerns a nonarchimedean local field of characteristic
zero, a connected reductive source with twist of finite geometric outer
order, a quasi-split target with geometrically inner twist, and a
[geometric norm chart](GeometricNorm.md) with the data of `NormData`.
It asks that the interior of `strongLocus` be dense in the rational points
of the target. A point is in this set if its geometric class is related to
a strongly regular geometric source point. A rational source representative
is unnecessary. This file states that density input and proves its
implications for the row laws.

## Transport of density

`LeviPerturbation.dense_common` first proves density of the ambient-regular
points among regular Levi points. At a given regular point, the central
cocharacter from `genericRegular` in `LeviSeparation` makes all but finitely
many translates ambient-regular. `chooseParameter` from `StableSeparation`
allows a translate in any prescribed neighborhood, using uncountability of
the parameter group and second countability of its image.

At a common regular point `LeviCoordinates.near_image` shows that every
sufficiently close ambient class meets any given open Levi neighborhood.
The parabolic product embedding supplies an ambient open set cutting out
that neighborhood on the Levi. `RegularSlice.near` moves nearby points
into the open set along the full twisted centralizer. By `centralizer_map_eq`
this centralizer is the image of the Levi centralizer, so the slice lies
in the Levi chart.

For geometrically inner twists on both sides, every nonempty open Levi set
contains a regular point by `TransitionDensity.dense_regular`, hence a common
regular point by perturbation. The preceding neighborhood assertion pulls
the interior of a dense conjugation-invariant locus back densely whenever
that interior is dense. Indeed a nearby ambient point in the interior can
be conjugated into the prescribed Levi set. Continuity of conjugation and
invariance give interior membership there. This proves `dense_pull`.
`strong_conj` verifies the needed invariance for `strongLocus` by extending
the rational conjugator to the geometric field.

## Consequences of the input

* `strong` uses openness and continuity of auxiliary projection. Intersecting
  with the dense interior of the regular locus upstairs gives even a dense
  interior in the regular subspace.
* `ambient` first uses `dense_pull` on the downstairs Levi chart, then pulls
  back through the lower auxiliary projection. The open set so obtained
  meets the dense common regular locus upstairs. Compatibility of projection
  with the embeddings identifies these points as ambient matching rows.
* `common` intersects the dense ambient rows with the dense interior of the
  lower matching rows. The openness in this step is essential.

`NormDensityStatement.laws` applies `RowLaws.of_density` to these three
results. Thus all three density requirements in that construction follow
from the one statement on the endoscopic space.
