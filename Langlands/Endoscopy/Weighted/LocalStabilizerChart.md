# Centralizers at all ordinary representatives

`LocalStabilizerChartStatement` takes a `LocalLieFamily` over a nonarchimedean
local field $F$ and assumes `WeylUnitCentralizerStatement` for its Levi pinning.
Fix a regular parameter, a toral representative $X$ of it, and any ordinary
class used by the family. Write $y_c$ for the rational Levi endpoint of the
chosen geometric transporter for this class.

There is an affine maximal torus $j:T\to M$ representing the Lie centralizer of
$y_c$ in the Levi group. Its geometric characters carry a `ToralChart` at the
same $X$. Given any affine model $T'$ and field isomorphism $f:T'\to T$, the
map on rational points induced by $T'\to T\to M\to G$ is a topological
group isomorphism onto the **ambient** stabilizer of the point of the Lie sum.
The ambient assertion here concerns rational points.

This is an internal step for comparing the measures of induced Lie sums. The
endpoint is conjugate to the given rational base point by construction in
`GeometricLie`. Thus it can be diagonalized using the same pinned vector.
`ToralConjugationStatement` and `ConjugateToralChartStatement` explain the
Levi torus and chart. The hypothesis `LocalOrbit.inside` puts every element
of the ambient rational stabilizer in the image of the Levi. The closed Levi
inclusion is injective on Lie algebras, which allows recovery of the Levi
stabilizer there.
