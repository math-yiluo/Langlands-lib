# Regularity of residue coefficients on a crossing plane

`HasContinuousBlockSumOn` means that the block sum varies continuously on a
specified set of parameters for each smooth compactly supported profile and
every target height translation with zero source translation. Its theorem
`coefficient` recovers continuity of each unweighted coefficient on the set
if the parameter map is continuous there and every parameter has distinct
entries. Choose a profile whose weight is nonzero at the given point by
`exists_laplaceWeight_ne_zero`. Apply `HasHeightShiftLimits.coefficient` to
the neighbourhood filter within the set. The filter contains the point in
every neighbourhood, so the recovered limit must be the value of the
weighted coefficient there. Division by the continuous weight recovers
continuity of the coefficient.

On a labelled strip as in `HasBlockStrip.shift`, the grouped residue of the
translated sum is continuous on the whole crossing chart. In fact, the
regular numerator of `HasAlignedStripBounds.exists_regular` divided by
`SingletonMove.otherGaps` gives this residue. The pole separation conditions
ensure that this divisor never vanishes there. The formula follows by taking
the punctured transverse limit on which the cleared denominator is nonzero.

`HasBlockStrip.continuousOn_residue` applies the coefficient argument to this
continuous family, using the weighted residue identity on the set where the
spectral entries are distinct. This set has full volume by
`ae_injective_planeParameter`, so `HasBlockStrip.aestronglyMeasurable_residue`
gives almost-everywhere strong measurability of each unweighted coefficient
on the crossing plane. No continuity of the separate residues at collisions
is needed.
