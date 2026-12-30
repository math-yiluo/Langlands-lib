# Interior of the rationally matched locus

`LocalMatching.matchedLocus` consists of points of the target group
related to some regular rational source point. It is invariant under
geometric twisted conjugation and contained in the strong norm locus.
`isOpen_matchedLocus` proves openness in the ambient group in characteristic
zero. This is a derived local result for the regular transfer equations of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2.4 (pp. 34–35) and I.4.11(i) (pp. 95–96).

Take a matched point, an auxiliary lift and a regular source match $p$.
By `NormLift.translate`, sufficiently small translations of the target
by its neutral centralizer are related to translates $zp$ given by the
local inverse norm. The source translation tends to the identity in the
rational stabilizer. `RegularSlice.geometricStabilizer_near` shows that
the full geometric stabilizer of $zp$ is abelian. In a norm diagram this
gives regularity at the torus parameter by `NormChart.model_of_commutative`
after conjugation. Hence the translated target is strong. Regularity of
the related rational point $zp$ follows by `NormData.model_of_strong_related`.

On the slice upstairs the projected difference from the base point
belongs to the neutral centralizer downstairs. This proves matching on
a small part of the slice. Nearby auxiliary points are conjugate to
points there by `RegularSlice.near`. Projecting the resulting neighborhood
by the open auxiliary projection proves the assertion.

By `interior_of_nonzero`, any nonzero matching sum therefore lies above
the interior of the strong norm locus. `transfer_compact` applies
`transfer_strong` with this fact. Given `SliceVariation` and `CompactRows`
for the source test, one stable test supported over the strong locus
solves every strong row equation. These two hypotheses are retained.
