# Matrix and lattice bounds from the shifted Harris test

`CrystalPeriod.ShiftedTestStatement` concerns a Harris test datum `T`, an
extension point $\delta$ and a natural number $s$. Write $\delta_s$ for the
$s$-fold arithmetic twist of $\delta$ and $H$ for `T.extensionSubgroup`.
Suppose the chart level agrees with the given prime-local hyperspecial
level and $\delta_s\in H\,T.\mathrm{representative}\,H$.

* In the geometric chart of `T`, each of $\delta$ and $\delta_s$ lies in
  the matrix order, as does $p$ times its inverse.
* There is a `BinaryPosition` of $\delta_s$ whose number of ones at each
  embedding $i$ of the CM field into $\mathbb C$ equals `C.hodgeFunction i`.
* For the reference lattice $\Lambda$ over the extension integers and
  $\Phi_\delta(x)=\tau(x)\delta^{-1}$ with arithmetic coefficient Frobenius
  $\tau$, one has $p\Phi_\delta(\Lambda)\subseteq\Lambda$ and
  $\Lambda\subseteq\Phi_\delta(\Lambda)$.

This is an internal consequence of the local test and the right order of
`periodReference`. The bounds come from `phi_orders` and Frobenius
stability of the order. The counts compare the determinant of the binary
diagonal in `MatrixBounds.position` with that of `T.representative`.
The comparison `periodRightOrder_eq` then gives the two actions on the
reference lattice. These conclusions use the double coset directly,
without a tuple frame or a determinant condition on a tangent space.
