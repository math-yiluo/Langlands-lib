# Admissibility for the Harris stabilizer

`harrisSimilitudeNormOneCompactEquiv` identifies the Cartan fixed subgroup with its pullback inside the norm-one group. Both maps preserve the underlying similitude point and are continuous by the subspace topologies.

`isAdmissible_harrisStabilizer` transports admissibility across this equivalence. The compact factor of the Harris stabilizer has index at most two in the pullback, so `isAdmissible_iff_of_normOneCompactStabilizer_le` gives admissibility for that factor. An intertwiner for the full Harris stabilizer restricts to an intertwiner for the compact factor with the restricted finite-dimensional source. The latter intertwiner space is finite-dimensional, so the former is finite-dimensional as well.
