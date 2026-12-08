# The complex polar compact chart in the archimedean matrix group

The chart `polarCompact` from `ComplexCompactMellin` takes values in the
unitary matrices of size two. Its bottom row at \((t,\theta)\) is
\((\sin(\arcsin t),\, \cos(\arcsin t)e^{i\theta})\). This module gives its
smoothness on \((-1,1)\times\mathbb R\) as a map to the real manifold of
invertible complex matrices. The entries are smooth by the scalar rules
for inverse sine, trigonometric functions, exponential and conjugation.
The inverse of the open embedding of matrix units into matrices gives
the target chart.

The coordinate insertion `glCoordinateEmbedding` preserves the entries
on the inserted coordinates and has constant entries on the complement.
This proves smoothness of that insertion by the same matrix-unit chart.
`complexPlacePolarCompact` then composes the polar chart with this insertion
and the smooth single-place inclusion from `ArchimedeanPlaceRestriction`.
The result is a smooth chart into the mixed archimedean matrix group on
the same strip, including its endpoint line \(t=0\) for the radial Mellin
coordinate. The single-place chart is also continuous on the whole plane
by continuity of the scalar entries and the open embedding that sends a
matrix unit to its underlying matrix.
