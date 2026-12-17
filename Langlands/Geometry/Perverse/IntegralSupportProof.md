# Geometric stalks and the support bound under pullback

`Langlands.Geometry.Perverse.integralSupport` proves
[IntegralSupportStatement](IntegralSupport.md). The stalk calculation
works for every scheme morphism $p:Y\to X$. Integrality enters in the
comparison of dimensions.

## Vanishing at a point

Fix $y\in Y$ and a degree $q$. For $M=H^q(K)$ the isomorphism
`pullOrdinaryIso` identifies $p^*M$ with $H^q(p^*K)$. Both sheaves are
constructible, so [geometric evaluation](GeometricEvaluation.md)
identifies vanishing of each chosen fibre with membership in the
corresponding `stalkZeroLocus`.

That locus tests pullback along every point over a separably closed field.
If $p(y)$ belongs to it for $M$, compose each geometric point over $y$
with $p$. Functoriality of pullback puts $y$ in the locus for $p^*M$.
Conversely, take $s$ over $y$ with field a separable closure of
$\kappa(y)$. Vanishing of $s^*p^*M$ gives vanishing along the single
point $p\circ s$. Constructibility of $M$ lets
`mem_stalkZeroLocus_of_isZero_upperStar` promote this to vanishing at
every geometric point over $p(y)$. Thus `stalkZero_pull_iff` compares
vanishing without choosing an identification of the residue field closures.

## Dimensions and the upper bound

Suppose $p$ is integral. Each scheme fibre is affine with coordinate ring
integral over a field. Every prime of this ring contracts to a maximal
ideal and hence is maximal. The fibre is a $T_1$ space, as is the
corresponding subspace of $Y$ by `fiberHomeo`. Two points in the same
fibre related by specialization must therefore coincide.

In the scheme point order $a\le b$ means that $b$ specializes to $a$.
Continuity preserves this order, and the fibre argument shows that $p$
preserves strict inequalities. In the other direction, closedness gives
$p(\overline{\{y\}})=\overline{\{p(y)\}}$, so every strict specialization
of $p(y)$ lifts to a strict specialization of $y$.
`Order.height_eq_of_strictMono` equates the two heights. Expressing the
dimensions of the point closures by these heights gives
`dim_closure_integral`, including the case of infinite dimension.

At each nonzero stalk, [the upper bound](Basic.md) asks for $q\le n$
and $\dim\overline{\{y\}}\le n-q$. Both tests transfer from $p(y)$
to $y$ by the two comparisons. If $p$ is surjective, choosing a lift
of each $x\in X$ transfers them back, giving `le_pull_integral_iff`.
