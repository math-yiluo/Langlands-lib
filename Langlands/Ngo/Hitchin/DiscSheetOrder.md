# Orders on the sheets of a tame extension

Take a finite extension $F/k((t))$ with `Coordinates` $c$ and write $B$
for the integral closure of $k[[t]]$ in $F$. The order `tameOrder c` takes
values in `Multiplicative ℤ`, whose identity represents order zero.

`order_of_maximal` treats an element of $F^\times$ represented by a generator
$a$ of a maximal ideal of $B$. The isomorphism `c.integerEquiv` carries
$(a)$ to the maximal ideal $(T)$ of $k[[T]]$. Thus the image of $a$ equals
$T$ times a power series unit. Transport the unit back to $B$ and use the
compatibility of the integral and field coordinates to express the given
element as `tameParameter c` times an integral unit. Multiplicativity,
`tame_integral_spec` and `tame_parameter_spec` give additive order one.

`branch_orders` applies this calculation to the identity sheet of a lift
from $\operatorname{Spec} B$ when the inverse image ideal of the mark $y$
is maximal. By `branch_parameter` the field element is represented by a
generator of this ideal, since the deck transformation at $1$ is the identity.

For each $g\notin\langle h\rangle$, assume the translate by $\tau(g^{-1})$
sends the closed point of the local ring $B$ away from $y$. Every point of
$\operatorname{Spec} B$ specializes to its closed point, so the inverse image
of the closed singleton $\{y\}$ is empty. The support of the pulled back
ideal sheaf is empty as well, giving the unit ideal by `branchIdeal_top`.
The generator provided by `branch_parameter` is now a unit of $B$.
`tameOrder_one_iff` gives order zero for its image in $F^\times$.
