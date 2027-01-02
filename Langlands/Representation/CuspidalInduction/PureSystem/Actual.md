# Purification on the reduced building

`CuspidalInduction.RootMotion.Actual.purifiedClasses` specializes
[`System.purify`](Purification.lean#L81) to the reduced building of the
parahoric data $D$ over a nonarchimedean local field $F$. It takes chart
data $h$, the [point models](../ParahoricReduction.lean#L23) for its weak
and strict levels, and a coefficient field $\kappa$ in which the residue
characteristic $p$ is nonzero. The models identify the depth-zero groups
using integral points and the positive subgroup of the special fibre
quotient. By [`pro_of_models`](../ParahoricReduction.lean#L28), every
strict level is pro-$p$. Hence `strict_units` supplies invertible pro-order
at all points and depths by
[`InvertibleProOrder.of_isProPSubgroup`](../../Compact/ProPOrder.lean#L22).

For $0\le s<b$, start with a finite equivariant [system](../LocalCenter/System.md)
on the old [grid](../DepthGrids.lean#L83) with cuts `0 :: b :: past`.
The output is a system at $s$ with cuts `0 :: s :: b :: past`.
[`planeFacts`](ActualPlanes.lean#L58) and the
[whole-face property](../CutStrata.lean#L71) discharge the geometric
hypotheses. Thus the output has equivariance, finiteness and the face
identities on this refined grid. Its selection is definitionally
[`pureAt`](Criterion.lean#L47). The old incident cell of grade $n$ in
[`keep_pureAt_iff`](Criterion.lean#L58) supplies both the restriction test
and an offered plane for the purity test.

For every positive $n$, `purifiedClasses_laws` records this formula and
the product identity $a_x f_x=a_x$ for the purified idempotent $a_x$ and
the floated idempotent $f_x$, by
[`Sel.le_iff_center`](../LocalCenter/Center.lean#L211). Support lies in
[`oldStar`](Criterion.lean#L70), the union of the closures of the old
cells of grade $n$ supporting a selected class. `support_classes` identifies
this condition of supporting a class with nonvanishing of the category-center
idempotent, using injectivity and the value of the empty selection in
[the center](../LocalCenter/Center.lean#L180). With pure propagation of the
input, [propagation and support equality](Purification.lean#L97) hold for
the output.

`averaging_propagation` applies
[`initial_propagation`](Propagation.lean#L31) to the irreducible constant
modules selected by [averaging](../LocalCenter/Averaging.lean#L66), then
uses the laws for the first purification. `recut_propagation` applies
[`PurePropagation.subdivide`](Propagation.lean#L59) with
[`more_cuts`](../RecutGrid.lean#L45) for any enlargement of the list of
cuts at fixed depth.

For a smooth representation and a matching [stage](../Stage.lean#L16),
let $n$ be the dimension of the support of its old operators. The stage
has nonempty evaluated support and finite-dimensional operator ranges.
`purifiedClasses_evaluation` evaluates the category-center idempotent on
the restriction to $G_{x,s+}$. This is definitionally the action used in
[`evaluate_top`](Cut.lean#L110) and [`evaluated_top_image`](Cut.lean#L153).
Consequently the operator is `E.cut.purified` and its image is the sum
over incident top offers of the intersection of the old image with the
pure space of the offer. This computation makes no support equality claim
for the evaluated operators.
