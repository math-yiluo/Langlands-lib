# The finite lift in the chart at infinity

`FiniteLift.infinityChart` embeds the ring of the second affine chart into
the chosen splitting field $T$ via `DiagonalPencil.otherChart` and the
cover function field $E$. This embedding respects the same constant field
as the first chart by `infinityConstants`.

Let $c\in E^\times$ be the degree $m$ transition factor from
`DiagonalDilation` and let $Y$ be the original toral vector in $T$.
`infinityVector` is $c^{-1}Y$. Its character evaluations transform by
the same Weyl action over $E$ since the scalar belongs to $E$.
For a tuple of sections, `infinityVector_image` identifies the image
in the endoscopic quotient with the generic point of the second chart.
Indeed `genericPoint_dilation` expresses the first point by dilation
of the second by $c$, and `LeviQuotientChart.point_smul` expresses
scaling on the quotient by the same homogeneous weights. The two
dilations cancel.

The second chart coordinates of the tuple belong to its ring. The map
on invariants therefore factors through this ring by the chosen generator
isomorphism. Integrality of the toral algebra over the invariants gives
`infinityVector_isIntegral` on each lattice character. The resulting
additive map into the integral closure is `infinityIntegral`.
