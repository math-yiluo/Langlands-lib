# A uniform commutator estimate

Fix compact subsets $Y,L$ of the Lie algebra and use the maximum norm in
finite coordinates. `OrbitPhase.commutator_bound` gives $C\ge1$ and an integer
$m\ge0$ such that for every regular $z\in L$ and $w=g\cdot y$, $y\in Y$,

$$
 \min(1,\|D(z)\|^m)\,\|w\|\le C(1+\|[z,w]\|).
$$

Here $D$ is `lieDiscriminant`. The constants are uniform even as regular
points approach a singular element of $L$.

If there is no regular point the assertion is vacuous. Otherwise choose a
maximal torus from one regular centralizer. An affine linear embedding supplies
a matrix representation with injective differential over the algebraic
closure. Apply `OrbitPhase.exists_power_mem` to these data. This gives the
exponent $m$ for the coefficient $p$ indexed by the dimension of the torus.
By `rank_eq` and `lieDiscriminant_eq_signed_coeff`, $\|p(z)\|=\|D(z)\|$ at
every regular point.

The analytic observation `ideal_bound` follows by induction on ideal
membership. On a fixed compact set, if all generators have norm at most $b$
at a point, each given member of the ideal has norm at most a constant times
$b$ there. Addition uses the triangle inequality. Multiplication uses a
uniform bound on the continuous polynomial multiplier.

For $\|w\|>1$, take $a$ to be the inverse of a coordinate of maximal norm.
Then $\|a\|\|w\|=1$ and $aw$ has a coordinate equal to one. Evaluate the
four blocks of `equations` at $(z,aw,0,ay)$. They stay in the compact closed
ball of radius $M$, where $M\ge1$ bounds both compact sets. The product
constraint vanishes. The characteristic coefficients agree by conjugacy, and
the commutator and final block have coordinates bounded in norm by
$\|a\|(\|[z,w]\|+\|y\|)$. Applying `ideal_bound` to $p^m$ and multiplying
by $\|w\|$ proves the estimate with the constant enlarged by a factor $M$.
Taking the maximum with one also covers $\|w\|\le1$.
