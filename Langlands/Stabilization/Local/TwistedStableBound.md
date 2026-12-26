# Compact support under stable subtraction on auxiliary spaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.9(1)–(2), pp. 954–955, treats the compact weighted
recursion. VIII.2.5, pp. 960–961, passes the support assertion to the
stable subtraction by induction. This module gives the corresponding
support implication for the auxiliary targets used in
[`TwistedBounds`](TwistedBounds.md).

Fix a stable Levi space $Y$ with its auxiliary central extension.
`AuxiliaryStage` specifies an ambient auxiliary space and compatible
Levi inclusions above and below the central projection. Ordinary tests
on the upper group use the trivial twisting character. `AuxiliaryRecursion`
supplies the compact maps and rows satisfying VIII.1.9(1) for each fixed
stable geometric input. This data alone suffices for the evaluation
and descent criterion below.

For the support assertion `AuxiliaryStage.PointInput` adds the point
formula for the uncorrected row $J$. It uses compatible ordinary source
data upstairs and the Levi inclusion of the auxiliary chart. If $d$ is
carried over $O$ downstairs, $J(d,\cdot)$ belongs to the linear span
of forms with a point limit at upper points projecting into the closure
of $O$. Here support over $O$ means annihilation of auxiliary tests
vanishing over $O$. A stable sum may involve several upper points.

At a singular point the test can vanish on its orbit while the weighted
limit is nonzero. The corrected sum in vol. 1, II.1.5(1), pp. 194–196,
samples conjugates of central perturbations that can leave a neighbourhood
of the original orbit. `PointPerturbation.HasLimit` uses the upper
`ArthurData.perturbedJ` integrals of [the perturbation model](TwistedPerturbation.md)
with coefficients fixed for all tests. The compact estimate comes from
simultaneous vanishing near the identity for all intermediate integrals
outside a compact bound. Projecting and enlarging that bound handles
the closure of $O$. Existence of these point expansions, including the
lift from the auxiliary data and the choice of correction coefficients,
remains an input.

`AuxiliaryTree` combines such recursions by a
[`StableSystem`](StableTheta.md) with decreasing dimension, transfers
and projections to the stable test quotients. Its `row` performs the
subtraction in the algebraic dual of the space of stable geometric
inputs and then exchanges the two arguments. `RecursiveRows` requires
one such presentation at each central parameter, with the indicated
target space and `PointInput` at every ordinary stage.

`TwistedStableBoundStatement` asserts that evaluation at $d$ commutes
with this subtraction. The stable formula on projected ordinary tests
holds exactly when the subtracted rows kill the projection kernels at
every node. This criterion leaves the stability assertion of VIII.4.2
open. Independently, `RecursiveRows` implies `StableRowSupport`. For
each parameter and stable test class there is a single compact Levi set
whose conjugates meet every support over which the row can be nonzero.
The result is conditional on the specified recursions and transfer
data, including the identification of each target.
