# Polynomial bounds and integrability on a crossing plane

`residueCoefficient` evaluates an unweighted transverse residue in the
coordinates of the shorter plane. `HasClearedDiscGrowth.residue_bound`
controls its product with the remaining denominator at every point with
distinct slot values, assuming the translated limits for all profiles.
The marked pair belongs to the aligned denominator, so the auxiliary disc
has positive radius. Along the punctured line the denominator is eventually
nonzero. Factor out the singleton gap and use
`HasProfileGapLimits.tendsto_coefficient` together with continuity of the
remaining denominator to pass the disc inequality to the limit.

Under the hypotheses of `HasBlockStrip.shift` and distinct real slots on
the crossing chart, the limit hypothesis follows from
`HasBlockStrip.profileGapLimits`. All slot values remain distinct on the
plane. `HasBlockStrip.continuousOn_residue` gives measurability, and
`SingletonMove.exists_remaining_lower` gives a positive uniform lower bound
for the remaining denominator. Dividing by this bound and using
`one_add_norm_planeParameter_le` proves polynomial growth in the Euclidean
imaginary parameter.

If the shorter chart has matching ranks, `integrable_weightedPlaneKernel`
now gives integrability after restoring both Laplace factors for a smooth
compactly supported profile. `HasBlockStrip.groupedEntry_residue_eq_sum`
combines `groupedEntry_residue_blockSum` and `groupedPlanePairing_eq_sum`
to integrate the residue one Weyl term at a time. The estimate for separate
terms uses distinctness on the real slice.
