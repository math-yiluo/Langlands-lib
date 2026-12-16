# Reduced curve families from generically étale covers

`IsGenericallyEtaleCurveCover.reducedCurveFamily` proves that for any map
$S\to A$ to the Noetherian parameter scheme of a cover $Y\to X\to A$ as in
`NormalizationModuliStatement`, the projection $Y\times_A S\to S$ is a
reduced curve family. This is an internal consequence of the cover hypotheses,
used to relate ordinary normalization moduli to the geometric point criterion
for simultaneous normalization.

Projectivity follows by composition with a finite morphism and base change.
Flatness follows by composition and base change as well. For a point $s$ of
$S$ over $b$ of $A$, the proof identifies the fibre as a finite flat surjective
cover of $D=X_b\times_{\kappa(b)}\kappa(s)$. `curveFiberToX` is the resulting
map from $D$ to $X$ by the fibre inclusion after projection. The pullback
of the cover along this map gives the desired fibre. Smoothness over the field gives
reducedness of $D$, and finite type gives Noetherianity. The étale open of
the cover pulls back to a dense open of $D$ because the field extension
induces an open map on the curves.

`reduced_of_dense_etale` explains why reducedness above this open suffices.
The inclusion of a dense open in a reduced Noetherian scheme is schematically
dominant and quasi-compact. Flat pullback preserves this schematic dominance.
The inverse image of the open is reduced by smoothness, so the whole source
is reduced.

For the dimension, `SchemeFiberGeometry.HasPureDimension.dim_eq` bounds the
height of each irreducible closed subset by the dimension of a component
containing it. A component exists by nonemptiness and supplies the reverse
inequality. Applied to $X_b$, this gives dimension one, preserved under the
field extension by the dimension theorem for varieties. Integrality bounds
the dimension of the covering fibre above by that of $D$, and a generalizing
surjection gives the opposite bound.
