# The twisted commutator Jacobian on the unipotent radical

`leviJacobian` proves `LeviJacobianStatement` (see [LeviCoordinates](LeviCoordinates.md)): for
Levi coordinates `L : LeviCoordinates α β` over a nonarchimedean local field $F$ of
characteristic zero,

* `L.chart.root y ^ 2 = L.modulus y` for every rational Levi point $y$, and
* at every toral point $y$, `L.chart.Jacobian y (L.jac y)`: the twisted commutator map of the
  chart has Jacobian $|\det(1-A_y^{-1})|_F$ on the radical Lie algebra.

## Proof

`leviJacobian_of_expCoordinates` (in `LeviJacobianReduction`) reduces the statement to
`L.ExpCoordinates` for all Levi coordinates: exponential coordinates on the chart subgroup
that linearize the action of each $y$ and are triangular for the group law along a
$y$-stable flag (see `RadicalExponential`). `LeviCoordinates.expCoordinates` provides them:

* The radical $U$ = `L.U` is affine and of finite type (fields of `LeviCoordinates`) and
  unipotent (`L.unipotent.1.isUnipotent`), and $F$ is a Hausdorff topological field of
  characteristic zero.
* So `Langlands.GroupScheme.Unipotent.exists_expCoordinates` (in `ExponentialCoordinates`)
  gives exponential coordinates on the rational points $U(F)$ with the rational point
  topology. Its action formula holds for every endomorphism of $U$; it is applied to the
  automorphisms `L.action y` and their inverses. Its flag is applied to the automorphism
  `L.action y`.
* `LeviCoordinates.expCoordinates_of_rational` (in `RadicalChart`) transports such coordinates
  on $U(F)$ to the chart subgroup through `L.radicalEquiv`, giving `L.ExpCoordinates`.
