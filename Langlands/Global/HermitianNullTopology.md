# Topology of the null-vector stabilizer

Let $D$ be a finite free algebra over a commutative topological ring $R$. Assume the module topology makes $D$ a topological ring. For an involution $\sigma$, a symmetric unit $a$ and any $c$ with $c+c=1$, `frameNullHomeomorph` upgrades `frameNullCoordinates` to a homeomorphism between the stabilizer of $(0,1,0)$ and the product of the line group, $D$ and the skew subspace.

The topology on the isometry group comes from the units in the endomorphism algebra. The forward coordinate functions are continuous by evaluation on columns. For the line multiplier one also evaluates the inverse to obtain continuity into the unit group. Conversely, `continuous_frameUnitary_of_eval` tests continuity on the values of the maps and their inverses by reconstructing endomorphisms from a basis. `IsFrameLineData.apply` expresses these values in terms of the coordinates, using `frameNullShift_inv` and `frameNullMiddle_inv` for the inverse. The middle entry is recovered by subtracting $c\,\sigma(p)ap$ from the skew coordinate.

If $D$ is Hausdorff, the line group, the skew subspace and the null-vector stabilizer are closed in their respective ambient spaces by their defining equations.
