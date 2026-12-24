# Compatible powers at the twisted Levi origin

The finite pinned chart and the geometric Levi chart use different
semidirect products. `PinnedField.common_power` gives a positive exponent
and a rational Levi point representing that power in both products. It
provides the origin comparison used by `LeviPowers` when applying the
compact decomposition of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §4.2, pp. 141–142, in the Levi and the ambient group.

Assume `IsCorootCorrection` for the twisted Levi model. The pinned
ambient automorphism restricts to the diagram automorphism, and the
image of `DiagramOrigin.x` is the inverse of the geometric correction.
`geometric_correction` identifies the latter correction with the point
over the maximal unramified field in `DiagramPinnedOriginStatement`.

The comparison map `geometric` extends coefficients of the finite chart
to the separable closure. It carries extended rational points to
`twistRationalMap` and intertwines the pinned action by naturality of
base change. `rational_levi_power` uses `corootCorrection`,
`finitePinnedChart` and `twistedPower` for the subgroup of rational Levi
points. The origin has rational coordinate one, so the power belongs to
the image of that subgroup.

`left_power` compares the first components by induction using the
semidirect product law and the intertwining relation. To kill the second
component in the geometric Levi chart, multiply the exponent from
`rational_levi_power` by a positive order of the diagram automorphism,
acting via `DiagramOrigin.action`. The first component equality then
identifies the desired rational point by cancellation of the monomorphic
Levi embedding. This proves `common_power` without any finite order
assumption on the original twisted unit point itself.
