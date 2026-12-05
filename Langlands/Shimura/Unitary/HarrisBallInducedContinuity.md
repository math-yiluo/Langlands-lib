# Continuity of the induced action on the negative ball

`Langlands.Shimura.ballMeasureOnSubtype` transports the invariant measure
`ballMeasure` to the open negative ball via the subtype inclusion. The measure
is finite on compact subsets, hence locally finite. The inclusion pushes the
subtype measure forward to `ballMeasure`, since the latter is concentrated on
the ball. The fractional transformations restrict to continuous
measure-preserving maps `ballCoordinatesMap` on this subtype.

`Langlands.Shimura.continuous_ballInduced` shows that the induced isometric action
is jointly continuous when the matrix homomorphism is continuous and the
parameter group is first countable with continuous inversion.
The fractional transformations vary continuously in the compact-open topology
on the subtype. Its locally finite measure is regular, so Mathlib's
`Continuous.compMeasurePreservingLp` gives joint continuity of pullback there.
The measure-preserving subtype inclusion gives an isometric embedding of the
ambient \(L^2\) space that intertwines the pullbacks and transfers their
continuity to the ambient space.

The stabilizer factor depends continuously on the parameter at each point of
the ball by continuity of the reflection section and the fractional
transformations. Its action on each fiber therefore falls under
`Langlands.continuous_isometryFamilyLp`. Composing the pullback with this
multiplication gives the asserted continuity.
