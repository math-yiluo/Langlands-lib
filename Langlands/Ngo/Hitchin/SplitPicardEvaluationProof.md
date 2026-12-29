# From geometric torus evaluations to the two marked Picard formulas

`splitPicardEvaluation` proves [SplitPicardEvaluationStatement](SplitPicardEvaluation.md).
This is a fibrewise reduction for the component calculation in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
pp. 72–73, as used in §5.5, p. 98. It assumes the disc and branch
comparisons, the marked tame sheet comparison with its six inputs, and
the marked Picard comparison. Interpolation of the maps in families is
outside this result.

## The marked component and evaluation

Fix a geometric parameter, a regular mark $x$, its lifts $t,r$ and a
split cameral pair $L=(L_1,L_2)$. `IsSplitCameralPair.exists_component`
gives a marked component $A$ realizing this pair. The equation for $t$
and regularity at $x$ put the image of $t$ under the toral projection
in the regular locus. Thus `SplitComponent.regular_nonempty` supplies
the nonemptiness needed to choose a deck-equivariant torus evaluation
extending the full chart.

Apply `MarkedPicardSheetsStatement` with the original $x,t,r$ and $A$.
Its remaining sheet hypothesis follows from `MarkedTameSheetsStatement`
using this evaluation and the disc centre, once the required branch
rotations have been supplied.

## Rotation using only the Weyl group order

For each closed exceptional point $y$ in the sheet test, the images of
its stabilizer in $L_2$ and its Weyl inertia subgroup in $W$ agree in
$W\rtimes\Theta$. Both embeddings are injective, so the orders agree.
The Weyl subgroup order divides $|W|$. After casting to the geometric
field, this makes the stabilizer order a unit and hence nonzero.

The geometric base curve is smooth of relative dimension one, proper and
geometrically connected by base change. `SplitComponent.curve` gives a
smooth curve of relative dimension one on the marked component and a
finite flat projection to the base curve. Over the nonempty regular open,
`SplitComponent.etale` gives étaleness and `SplitComponent.torsor` gives
simple transitivity on geometric fibres. The underlying set of the
semidirect product is equivalent to $W\times\Theta$, so its subgroup
$L_2$ is finite. These facts allow `RotatingBranchStatement` with
`DiscBranchStatement` to supply the rotation at $y$. Finiteness of
$\Theta$ suffices throughout.

## The two formulas

The marked Picard comparison returns both `SinglePicardFormula` conclusions
unchanged. Under the affineness hypothesis for each specialized group,
the cocharacter map surjects onto Picard components and every framed
modification realizing a cocharacter has that cocharacter’s image as its class. For the
neutral model the image on dual points consists of all $L_2$-fixed points.
For the full model the fixed point $\kappa$ must also satisfy
$L_1\leq W_0(\kappa)$, where `cameralReflectionSubgroup` generates
$W_0(\kappa)$ from the reflections whose coroots have value one at
$\kappa$.
