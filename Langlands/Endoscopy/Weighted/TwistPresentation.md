# From local twist presentations to group-class fibres

In Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§5.4, pp. 153–155, the connected centralizer in the passage from (2) to
(5) is attached to the chosen twist. `TwistPresentation` fixes that twist
within the full surviving family. Its ambient model, cover, faces, Lie
representatives and measures can vary from one twist to another. The
ordinary class labels, component indices and number of twists come from
the full family.

The hypotheses include exponential decomposition, the charts with both
subgroup inclusions, the original distribution formula for normalized
measures and the comparison of factors on refined classes. The factor
comparison includes the character of the change of representative and
the character of the refined transporter. It retains the twist multiplier
and applies to a factor on the covering representatives without imposing
semisimplicity on the covering Levi.

`expansion` uses `expansion_at` with the toral orbit, covering projection,
reduction and torus measure theorems, and the comparison theorem for
regular distributions. The prescribed factor comparison then gives
`FactorAt` for the same choice of measures as `IntegralAt`.

* `Identifies` requires multiplier one and a geometric row identification
  at every normalized choice of measures. `fibres` transports the Lie
  terms along this identification. `groups` averages the contributions
  with their original class labels.
* `Ramified` requires the adjoint character and integral transports of
  `LieDescentRow.Cancels` on each face. `scaled_fibres` puts the multiplier
  divided by the number of twists into the row scalar. `cancellation`
  takes the disjoint union of the face sets, preserving the geometric
  cancellation witnesses.

These are conditional assembly results. The construction of the local
presentations and verification of the geometric alternatives are separate
from the reindexing and measure arguments.
