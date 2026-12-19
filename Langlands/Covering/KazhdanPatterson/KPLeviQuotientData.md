# Compatible quotient data for the covered Levi

`KPTraceCoverData.LeviQuotientData` consists of a power-adapted section
on each covered block, finite nonzero right invariant measures on the block
quotients and such a measure on the Levi quotient for which ordered
multiplication of the chosen representatives preserves measure.
`nonempty_leviQuotientData` proves existence whenever the shape has at least
one block.

The construction uses the KP cover `inRank` in each block rank. Transfer the
Hausdorff, second countable and locally compact topology properties from this
cover by `fullBlockHomeomorph`. The same homeomorphism takes the closed
subgroup from `kpTrace_automorphic_topology` to the block automorphic subgroup.
`isClosed_blockAutomorphic_sup_power` gives closedness after adjoining the
determinant-power subgroup. Surjectivity of the block projection and of the
determinant gives sigma-compactness of that subgroup by
`sigmaCompactSpace_blockPower`. The section follows from
`PowerAdaptedSection.nonempty`.

Transport the measure of `kpTraceCoverMeasure` to the block quotient by
`blockQuotientHomeomorph`. Equivariance and surjectivity of the group
isomorphism yield invariance under every block translation. The internal
construction `exists_leviQuotientMeasure` then supplies the compatible
measure on the covered Levi quotient.
