# Restriction and detection of the middle upper bound

`Langlands.Geometry.Perverse.immersionSupport` proves
[`ImmersionSupportStatement`](ImmersionSupport.md). The two directions of the
support comparison use different dimension inequalities.

## Vanishing at corresponding points

Let $j:Y\to X$ be an immersion and $y\in Y$. For a constructible module $M$,
[`isZero_fiber_iff`](GeometricEvaluationProof.md) identifies vanishing of the
chosen geometric fibre with membership in `stalkZeroLocus`. Pullback preserves
constructibility, so the same criterion applies to $j^*M$ at $y$.
`mem_stalkZeroLocus_iff_of_isImmersion` identifies these two membership tests.
This proves `isZero_fiber_upperStar_iff` without choosing an isomorphism
between algebraic closures of residue fields.

Apply the comparison to $M=H^q(K)$. The isomorphism `pullOrdinaryIso`, obtained
from `leftDerivedUpperStarHomologyIso`, identifies $j^*H^q(K)$ with
$H^q(j^*K)$. Applying the fibre functor at $y$ gives `isZero_stalk_pull_iff`.

## Dimensions of point closures

For `le_pull`, suppose $H^q(j^*K)$ has nonzero fibre at $y$. The comparison
above gives a nonzero fibre at $j(y)$, so the bound on $K$ gives $q\le n$
and $\dim\overline{\{j(y)\}}\le n-q$. By continuity $j$ maps the closure
of $y$ into the closure of $j(y)$. The restricted map induces the subspace
topology since $j$ is an embedding. Hence
$\dim\overline{\{y\}}\le\dim\overline{\{j(y)\}}$, proving the bound on
$j^*K$ without a base field assumption.

For `le_at_image_of_le_pull`, assume $X$ is locally of finite type over a
field. Since an immersion is locally of finite type,
`Scheme.Hom.topologicalKrullDim_closure_singleton_apply_le` from
`WeilConjectures.AlgebraicGeometry.ClosurePointDimension` gives the reverse
dimension inequality. The bound on $j^*K$ therefore implies the bound at
$j(y)$. For a pair of immersions whose images cover $X$, `le_iff_of_cover`
lifts each point to either source and applies this implication there.
