# Constructing the regular slices for an adjoint action

`Langlands.Endoscopy.Tempered.adjointSlices` proves
[`AdjointSlicesStatement`](AdjointSlicesStatement.md) by combining
`transverseSection`, `raySection` and `frameMass` and then applying
`sectionSlices`.

First restrict the exponential chart. On the source of an ambient chart for
$z\mapsto\exp(z)-1$, a unit $u$ close enough to one carries $z$ back to
the source by conjugation. Conjugation commutes with exponentiation. If
$u$ commutes with $\exp(z)$, injectivity of the chart gives $uzu^{-1}=z$.
The units form an open subset of the algebra, so for any $w$ commuting
with $\exp(z)$ this applies to $u=1+tw$ for a sufficiently small nonzero
$t$. Cancellation gives $wz=zw$. The converse follows from commutation
with the exponential series. Pulling this neighborhood back by $i$ gives
a restriction of $e$, equivariant because $\rho$ is injective and
conjugation commutes with $\exp$, on which the stabilizer test is exactly
the linear centralizer test. Restriction leaves the underlying function,
and hence `FrameMass`, unchanged.

At each $x_r$, `transverseSection` supplies a section $\eta$ up to
arbitrarily small conjugacy. Apply `raySection` first with the entire
group allowed. It gives a single index $j$ and eventual conjugators $g_n$
with $s^{2n}(g_n^{-1}\cdot X_j)=\eta(b_n)\to x_r$. Extend the choice
of conjugators arbitrarily to the initial segment. The limit belongs to
the closure in the weight hypothesis.

Apply `frameMass` with ratio $a_j/c_r$ and density $c_r$. This gives a
compact open subgroup $K$ and both required intersection masses. Now use
the small conjugacy conclusion of the same transverse section with $K$.
The convergence, weight identity and masses give the hypotheses of
`sectionSlices`, which constructs the patches and evaluates their volumes.
