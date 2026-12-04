# The tame chart and the compactified Fourier chart

The tame chart at infinity is the affine line with coordinate `t` over the target trait. It is
the chart at infinity of the source projective line, base changed to the trait. The compactified
Fourier chart `V` is the base change of the source projective line to the trait, and
`tameInfiniteChartToProjectiveSource` is its projection to the source projective line.

`tameInfinityToInfiniteChart` embeds the tame chart into `V`. It lies over the target trait
(`tameInfinityToInfiniteChart_over`) and projects to the chart at infinity of the source
projective line (`tameInfinityToInfiniteChart_source`). It is the base change of that chart, so
it is an open immersion (`isOpenImmersion_tameInfinityToInfiniteChart`).

`tameInfinityPuncturedOpen` is the open `t ≠ 0` of the tame chart, and
`tameInfinitySourceUnit` is the coordinate `t` as a unit on it. The open also lies over the
trait inside `V` (`tameInfinityPuncturedToInfiniteChart_over`).
`tameInfinityPuncturedToGm` maps it to the punctured affine source line with coordinate
`x = 1/t`. `gmCoordinateInversion` inverts the coordinate of the punctured line over the base
field (`gmCoordinateInversion_over`). Inverting `x` recovers `t`
(`tameInfinityPuncturedToGm_comp_inversion`). On the open, the projection to the source
projective line is the affine chart composed with the map to the punctured line
(`tameInfinityPuncturedToInfiniteChart_source`). This uses the transition between the two charts
of the projective line, `x = 1/t`.

These are the coordinates on the source projective line used in Laumon 1987,
(2.5.3.1)–(2.5.3.2), printed pp. 165–167. The module `TameInfinitySpecialChart` treats the
special fibres.
