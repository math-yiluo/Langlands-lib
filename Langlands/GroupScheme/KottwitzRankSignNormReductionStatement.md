# A stable isometry criterion for the local rank sign

`KottwitzRankSignNormReductionStatement` says that the geometric condition
`KottwitzRankSignNormCondition` implies `KottwitzRankSignLocalStatement`.
This is an internal sufficient criterion. It isolates a computation with
binary norm forms that allows a change of ground field.

For a Killing diagonal $a$, `filled a` is the sum of squares with weights
$-a_i$ on nonzero lines and $1$ on radical lines. For two functions
$f,g:X\to K$ on a topological additive group, `NormStabilization k f g`
requires the following construction. In each of $k$ steps choose a
characteristic-zero nonarchimedean local field $E$ in universe zero,
a continuous additive surjection $\ell:E\to K$ and $d,t\in E^\times$
with $t$ not represented by $N(x,y)=x^2-dy^2$. Enlarge the domain by
$E^2$ and replace the functions by

$$
(z,x,y)\longmapsto f(z)+\ell(N(x,y)),\qquad
(z,x,y)\longmapsto g(z)+\ell(tN(x,y)).
$$

At the end require equality of the enlarged functions after an additive
homeomorphism of their domain. The field and map may vary between steps.
The use of an additive surjection allows, for example, a nonzero linear
functional from a finite extension with its usual topology.

For each connected reductive $G$ over such a local field $K$ of arbitrary
universe, with $G$ not quasi-split and with quasi-split inner model $Q$,
the condition asks for equal-length Killing diagonals of $Q,G$ whose filled
forms have this relation with $k\equiv r(Q)-r(G)\pmod 2$. The statement
includes affine hypotheses on both groups.

The motivation is the product and scaling formulas for the Weil index in
`Langlands.Theta.WeilIndex.OneDimensional` and
`Langlands.Theta.WeilIndex.Invariants`. A nontrivial additive character
stays nontrivial after composition with $\ell$. The two added forms then
have Weil indices differing by $(d,t)_E=-1$. Varying the character detects
the determinant square class, and the remaining sign measures the Hasse
invariants. The implication leaves construction of the stable isometry
as a hypothesis.
