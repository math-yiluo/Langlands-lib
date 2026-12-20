# The spin subgroup in the real Kazhdan–Patterson cover

For each size $m$ and integral twist $c$, `realSpinKPInclude m c` is a
continuous injective homomorphism from `RealCliffordSpin m` to the extension
of `realSpinKPCocycle m c` with `realSpinKPTopology m c`. It projects to
`realSpinLinear m` and maps scalar signs to the corresponding coefficients
of the extension. `realSpinKPModel m c` equips this extension with the
structure `RealSpinCover m`, including lifted positive triangular coordinates.

The construction combines the lift of `KPTraceSpinDeterminant` with the
cocycle coordinates of `RealKPSpinPullback`. Keep the coefficient from the
special linear lift and take the rotation as the general linear coordinate.
The determinant twist evaluates to one on rotations, so multiplication agrees
with multiplication in the special linear cover. Continuity follows by
writing the map in the two coordinates inducing the pullback topology.
On signs the special linear coordinate equivalence gives exactly the
coefficient inclusion. A spin element in the kernel is already a scalar by
the rotation formula, so injectivity follows from injectivity of the
coefficient inclusion. The projection kernel consists of these same central
coefficients. Finally, the covering property supplies triangular coordinates
by `RealTriangularLift.exists_of_covering`.
