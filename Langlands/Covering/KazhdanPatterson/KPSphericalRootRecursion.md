# The permutation recursion from torus commutators

`HasRootObstruction` asks that for each adjacent pair and $x\in F^\times$
with order outside $n\mathbb Z$, conjugating the rank-one torus factor $T(x)$
by some split integral diagonal multiplies it by a central element whose
character is nontrivial.

`recursion_of_torus` derives the permutation recursion from this condition,
`LatticeCommutesWithTorus`, and the order-one normalization of the uniformizer.
The positive and unit cases come from `KPSphericalRootCells`. For negative
order, the translated average at $T(x)$ is invariant under integral diagonal
multiplication on either side. If $\varpi^n x$ has positive order, the order
of $x$ is strictly between $-n$ and zero, so the obstruction forces the
average to vanish. Otherwise the dilation formula for $T(x)$ and the lattice
modulus on the simple coroot give the one-step shell identity. This proves
the pointwise shell law, to which `recursion_of_shell` applies.

`linear_recursion` specializes the result to the ordinary linear group.
Diagonal matrices commute and the obstruction condition is vacuous for $n=1$.
