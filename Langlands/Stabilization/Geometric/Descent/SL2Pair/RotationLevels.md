# First matrix at the split integral levels

In the product example for Arthur, *A stable trace formula II*, §1, (1.4),
the condition away from $S$ uses the [split subgroups](Levels.md).
`firstMatrix` projects a section of $SL_2\times SL_2$ onto its first
matrix. The projection commutes with change of scalars by the formula for
both coordinates of a section. It sends $c$ to the quarter turn.

`integralAt_of_level` expresses a point in the split level at $v$ by an
integral section. The [comparison on points](Global.md) carries this
section to its scalar extension. Each matrix entry therefore belongs to
the valuation ring. `firstMatrix_localSection` identifies the matrix of a
localized rational point with its image under the field embedding.

If an adelic element $g$ conjugates a rational point $x$ into the levels
outside $S$, `integralAt_of_conjugatesOutside` gives a conjugator $a$ for
the first matrix $X$ at every finite $v$ outside $S$. Take $a$ to be the
inverse of the first matrix of $g_v$, so that $a^{-1}Xa$ is integral in
the convention of [the local criterion](RotationLocal.md). Applying the
same level calculation directly to $c$ proves `integralAt_rotation` at
all finite places.
