# Haar measures in the inner Levi sums

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146 and §5.3, p. 151, compares integrals using corresponding
measures. This module gives a sufficient criterion for the comparison
of two occurrences of an induced lift when the measures supplied by the
two Lie descents have different normalizations.

Let \(m,n>0\). A `LieEvaluation.VolumeChart` pairs the rational classes
in two ordinary rows. For each pair it supplies a `VertexChart` and a
positive reference volume \(v\), which can vary with the class. The
original stabilizer measures give their maximal compacts volumes
\(mv\) and \(nv\), expressed by the compact-unit condition after
rescaling. The hypotheses on the left ambient group and its Haar
measure are the ones used by `VertexChart.matchedCoordinates`.

`dividedRow` divides the stabilizer measure by the factor on its side.
The two new compact volumes agree, so the vertex comparison identifies
the quotient coordinates. Dividing the stabilizer measure by \(m\)
multiplies the trivial-character integral by \(m\). A `VolumeTransport`
matches the roots and children of the two recursive evaluations,
preserves the subtraction indices and supplies charts at related rows.
Applying tower transport to the rescaled ordinary integrals and using
linearity proves \(mL=nR\) for the stable values.

`CompactLieData.withVolume` puts this factor inside the inner sum.
`HaarLink` pairs the Levi parameters, preserving the determinants and
the relative center indices. The preceding transport is required only
where the determinant is nonzero. Reindexing the finite sum then proves
`HaarLink.value_eq`. The construction does not assert the existence
of the charts or the compatibility of any particular local models.
