# Two chamber heights at a transverse place

This is the volume and integration calculation for a single varying coroot direction, derived from the segment formula `ChamberWeight.oneSegment`. It applies to height blocks without choosing a local parametrization of an orbital integral.

Suppose the set of vertices is $\{y,y+t x\}$, with $t\ge 0$ and $x$ in the nonzero projection space $V$. The old set consisting of $y$ has zero volume. The one-segment formula therefore gives $t\|x\|$ times the projected volume of a singleton in $V\cap (\mathbf R x)^\perp$. If $x=0$, the product vanishes. For $x\ne 0$ the latter space has dimension $\dim V-1$ by orthogonal decomposition. Hence the singleton contributes one in dimension one of $V$, and zero in higher dimensions. This proves `projectedWeight_endpoints`.

`HeightBlock.SegmentHeights` requires the negative chamber heights to have this range almost everywhere on the support of each density. The translation and nonnegative parameter may vary within each class. `HeightBlock.value_of_segment` applies the volume identity to the integrand. In dimension one the integral equals the norm of the direction times `HeightBlock.moment`, the class sum of the scalar parameters integrated against their densities. In higher dimensions all the integrands vanish almost everywhere.

For a parameter equal to a common degree on measurable shells and zero off them, `moment_shell` gives that degree times the sum of the density integrals over the shells. This last identity follows by expressing each restricted integral using an indicator.
