# The first two terms of a root action

This module refines the root translation argument of
`Langlands.Ngo.RootTranslationProof` for the two unipotent conjugations
in `KostantBigCellStatement`. The finite-coordinate weight comparison and
the calculation of the reduction of an additive tangent follow that module.
Here the conjugating point must lie in the specified root subgroup and we
need the linear term of its action on arbitrary weights.

Let $p$ be a split pinning over a field $k$. For a torus-equivariant map
$x$ from the additive group of weight $\alpha$, the restriction of the
adjoint representation has divided powers $D_m$. On a vector $v$ of
weight $\beta$, $D_m v$ has weight $\beta + m\alpha$ in finite Lie
coordinates by `dividedPower_mem_representationWeightSpace_of_equivariant`.
Evaluate the polynomial orbit at $c,0\in k$ and at a dual number $t$,
using `linearFunctional_affineAction_eq_sum` with the same finite bound.
Subtracting the second value and the infinitesimal coefficient of the third
from the first leaves coefficients
$$
 c^m-0^m-[\epsilon]t^m.
$$
For $t=0$ this gives `shifted`, the inclusion of the change in the sum of
the shifted spaces with $m\ge 1$.

For $w$ in the root space of $\alpha$, `splitRootSubgroup` gives a map
$x$ representing the root group and a tangent $\epsilon c$ mapping to
$w$. Take $t=\epsilon c$. By `Lie.equiv_adjoint_constant` and
`Lie.adjointDifferentialLieHom_apply_bracket`, the subtracted infinitesimal
coefficient is $[w,v]$. Both coefficients of indices zero and one now
vanish. Thus `firstOrder` gives a point $g=x(c)$ such that
$$
 \operatorname{Ad}(g)v-v-[w,v]\in\sum_{m\ge2}\mathfrak g_{\beta+m\alpha}.
$$
The point works simultaneously on all weight vectors. The calculation
uses no hypothesis on the size or characteristic of the field.

For a toral vector $H$ of nonzero root value $a=d\alpha(H)$, apply this
formula to the root tangent $-a^{-1}w$ acting on $H$. Its bracket with
$H$ is $w$ by `Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace`.
The remainder vanishes by reducedness (`SplitPinning.hasNoHigherRoots`).
This gives `rootTranslation` with $\operatorname{Ad}(g)H=w+H$.
On every weight space the bracket term has weight $\beta+\alpha$.
Putting it back gives the bound with $m\ge1$ in `shifted_of_firstOrder`,
which supplies the triangular action in `rootTranslation`.
