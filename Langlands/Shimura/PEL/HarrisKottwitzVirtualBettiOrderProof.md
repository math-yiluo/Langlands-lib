# Even order of the rational Betti determinant

`WittQuadratic.bettiOrder` proves `WittQuadratic.BettiOrderStatement`.
Let $x$ be the integral generator in the quadratic CM field $L$, and let
$X^2-tX+d$ be its given quadratic. Suppose Frobenius moves the chosen
embedding of $L$.

## Excluding roots in the prime field

Let $\rho$ be the constant coefficient map from the Witt vectors to $k$.
The sum and product identities for the Witt roots $a,b$ give
$$
  Z^2-tZ+d=(Z-\rho(a))(Z-\rho(b))
$$
over $k$. By `WittQuadratic.frobenius_swaps` and the formula for the
constant coefficient of Witt Frobenius, taking the $p$th power
interchanges $\rho(a)$ and $\rho(b)$. They are distinct by
`WittQuadratic.reduction_ne`. A root in $\mathbb Z/p\mathbb Z$ would map
to one of them under the canonical map to $k$ and would be fixed by the
$p$th power. This contradiction proves `no_root_mod_p`.

## The period lattice and its determinant

Map the equation for $x$ from the ring of integers to $L$. Restrict the
regular period frame $f$ to the rationals, obtaining an isomorphism $e$
from $M$ to the rationalized period lattice. Multiplication by $x$ in
$M$ is multiplication by the image of an element of $\mathcal O_M$.
Applying `VirtualCMModel.periodFrame_integral` to that element gives
stability of the integral lattice in the coordinates of $e$.

Now `quadraticLatticeOrder` gives nonvanishing and even rational order
for the determinant of the columns $e(b_i)$ and $e(x b_i)$ in the
rationalized integral basis. The formula `CrystalPeriod.jointFieldBasis_apply`
identifies these columns entry by entry with the matrix of $e$ in the
specified bases. Finally `wittOrder_rational` identifies the order of the
image of this nonzero determinant in the Witt fraction field with its
rational order.
