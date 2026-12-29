# Rational depth on a geometric line

This module supplies the valuation calculation behind `SubsystemMotion.GeometricBoundsStatement`. All coordinates lie in the separable closure $K$ of the given nonarchimedean local field. A nonzero coordinate belongs to a finite Galois subextension. The valuation there is the order of the norm divided by the degree, and the embedding into $K$ preserves it. Thus every finite value is rational.

`FixerTopology.coords` uses the chart expansion and reads the toral part on an integral basis of the character lattice. All toral inequalities follow from the basis inequalities by `FixerTopology.le_ord_of_basis`.

Give each toral index offset zero, and each root index the value of the initial position on that root. `exists_vector_depth` minimizes the coordinate valuation plus the offset over the nonzero coordinates of a nonzero vector $X$. This finite set is nonempty by injectivity of the coordinate map. Its minimum $q$ is the largest rational depth containing $X$.

`splitBound_scale` moves a nonzero scalar's valuation to the other side of every coordinate inequality. Consequently `depth_line` identifies the depth-$d$ condition on $cX$ with $\operatorname{ord}(c)\ge d-q$. The case $c=0$ follows separately from the valuation of zero.
