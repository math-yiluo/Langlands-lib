# Ordered generator data for the full even orthogonal parabolic

`matrixGenerator` proves `MatrixGeneratorStatement`. The ordered parabolic
$C$ supplies the `parabolic` field of `InducedLabels.OrderedGeneratorData`.
The other two fields require a common chart for the good reflections and a
single character that reads the residual component on the parabolic and is
trivial on all the integration subgroups. The proof constructs both from
the same identification $e$ of the ambient group with the full orthogonal
group. It assumes the analytic formulas in `MatrixIntegrals`, including
convergence and continuation.

## Reading the reflections on the connected Levi

Unfolding `Twists.conjugate` and substituting `Y.θ = C.θ` turns the lift
equation of $C$ into `SignedLifts`. To apply `reflectionLift` we now
compare the given full Levi section with a connected chart from
`evenLeviTopologyStatement`.

* If the flag has no wing or the last cut equals $M$, use the given
  splitting root in $L$. For the residual factor put $N=M-\mathrm{last}$.
  Send a connected residual matrix back to a special isometry by the
  inverse of `Comparison.specialEquiv`. Forget its determinant condition,
  take its full matrix via `Even.FullLevi.chart`, and apply the inverse of
  the residual identification $\iota$. This gives the required homomorphism
  into the residual packet group. Applying $\iota$ again cancels the last
  step. The full and connected product formulas then give the same entries
  of `blockAction` on each basis vector. This includes the residual binary
  plane when $N=0$.
* For a wing with last cut different from $M$, use the finished cuts and
  the identity residual element. The two formulas now give the same entries
  of `wingAction` for the specified wing.

In both cases `Comparison.coordEquiv` covers every row and column. Thus
`block_read` and `wing_read` give equality of the actual matrices. The GL
labels, widths and twist equations from `ReflectionCoordinates` are
unchanged, so `reflectionLift` gives one chart for all good positions.

## Reading the component on the parabolic

For a tuple $z$ of GL elements, prescribe the block at $\beta(j)$ to be
$\varphi_j^{-1}(z_j)$. Reindexing along the bijection $\beta$ gives the
whole tuple of blocks. This proves `blocks_surjective`, so the section
formula places every lifted Levi element in the matrix Levi. In the
wing case the residual group is trivial, so the formula at the residual
identity suffices.

For a parabolic element $z$, let $l$ be the lift of its projection. The
section equation gives $\operatorname{project}(l^{-1}z)=1$. By
`MatrixParabolic`,
$$
e(l)^{-1}e(z)\in N_s.
$$
Since $e(l)$ lies in the Levi, $e(z)$ lies in the full matrix parabolic.
In the block case choose blocks $a$ for the GL part of the projection as
above. If $h$ is the residual part, the section formula gives
$e(l)=\alpha(a,\iota(h))$. By `IsSemidirectDecomposition.projection_eq_iff`
the displayed membership identifies this element as the matrix Levi
projection of $e(z)$. In the wing case the wing, the nonterminal cut and
the trivial residual group suffice. In either case `evenParabolicSign`
gives a character $\chi$ whose ambient value is $1$ on the designated
identity subgroup and $-1$ outside it. On the parabolic the same rule
applies to the residual projection.

## Integration subgroups

At each good position, `MatrixIntegrals` supplies a `WeylKernel` common
to all residual classes. Its integration subgroup maps into the unipotent
radical of a flag that may depend on the position. By `Even.fullN_le_special`
this radical lies in the special orthogonal group. Pulling back by $e$
places the subgroup in the designated identity subgroup, hence in
$\ker\chi$. This proves `ReflectionIntegral` with the original kernel and
all its `Realizes` proofs, completing the data for `OrderedGeneratorData.tests`.
