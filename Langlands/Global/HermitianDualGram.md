# Reading a stabilizer displacement in dual Gram coordinates

Let $H$ be the invertible diagonal Gram matrix of a rational matrix chart $e$
for an adjoint involution. The chart `dualGramChart` conjugates $e$ by $H$.
Since $H$ is hermitian, so is its inverse. The adjoint relation for $e$
then gives the adjoint relation for the new chart with Gram matrix $H^{-1}$.
If $K$ is another diagonal Gram matrix and $K e(a)=H$,
`tensorMatrixChart_dualGram` expresses the extended action on $z$ as
$K e_S((1\otimes a) z)H^{-1}$ with the matrices extended to the same
scalar ring. The proof checks pure tensors entrywise and uses additivity.

The plane formulas work over a commutative base ring. Write the diagonal
coefficients of a chart $f$ as $(b+\theta(b),c)$ and their diagonal matrix
as $P$. For a unitary element $g$, suppose $f(g-1)=A P$. For
$v=(w,y,z)$ the column `planeDualColumn` is
$$
  t=(\theta(b)y+z,(c_jw_j)_j).
$$
It equals $P$ times the diagonal summand of $v$ in `planeCoordinates`.
Thus the extension of $g$ moves $v$ by `planeInsert` of $A t$, which sends
a column $(r,p)$ to $(p,r,br)$. Indeed the action preserves the other
summand pointwise, so subtraction in the decomposition gives the formula.

Testing on $((c_j^{-1}p_j)_j,0,r)$ gives $t=(r,p)$.
`IsDiagonalChart.planeEquiv_test` recovers $A t$ from just the first two
components of the displacement. For the dual Gram chart, $P=H^{-1}$,
so $A=K e_S((1\otimes a)(g-1))$. This explains the choice of dual
coordinates when comparing weighted displacements on different lines.
