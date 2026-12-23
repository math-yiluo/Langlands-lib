# A plane congruence subgroup with a prescribed block

Consider a diagonal Hermitian space extended by a hyperbolic plane as in
`HermitianPlaneOrbit`. Fix a subring $O$ stable under the involution, a
scalar level $n$ and diagonal entries $c_i$ in $O$ with right inverses
$u_i$. `planeWindow` tests vectors $(x,y,z)$ with $c_i x_i,y,z$ integral
in $O$. `planeGrid` imposes coordinatewise membership in a given additive
subgroup, without weights.

`HasPlaneCongruence` requires the displacement $g-1$ to send the test
set into the grid for $nO$. In addition the block read from the test
columns of `HermitianDualGram` must belong to a specified additive
subgroup $J$ of matrices. `IsPlaneCongruenceLevel` assumes that $J$ lies
between the matrices over $n^2 O$ and those over $nO$. This allows the
block condition to reflect the shape of a smaller group's order.

`IsPlaneCongruenceLevel.subgroup` imposes both conditions on an isometry
and its inverse. For multiplication the key observation is `error`.
Every vector in the grid for $nO$ is $n$ times an integral vector, hence
$n$ times a vector in the test set. Its displacement therefore belongs
to the grid for $n^2 O$. In particular the second isometry preserves the
test set and the correction term $(g-1)(h-1)$ in the product contributes
a block in $J$. This proves closure without any hypothesis about
stability of $J$ under adjoints.
