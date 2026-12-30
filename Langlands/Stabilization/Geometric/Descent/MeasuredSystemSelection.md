# Comparing the inner sums before changing coordinates

The induction step in Arthur, *A stable trace formula II. Global descent
formulas*, §1, pp. 15–16 and §2, (2.8), concerns the coefficients of the
centralizer. This module makes that step for an ambient orbital vector
using one solution of the recursion from *A stable trace formula I. General
expansions*, §7. The ambient vector is fixed even when its measured
presentations at different rational lifts use different local scales.

`MeasuredOrbit.problem` records the original descendant basis and its
coefficient family. `SystemInput` requires membership of that problem in
the resolved system, finite local unipotent classes, and ordinary measured
descent using the associated raw function. `SystemData` requires an
admissible ambient label, projection over the corresponding semisimple class
at the nonunipotent elliptic labels and a presentation with `SystemInput`
for each class admitting a bounded lift. The unipotent part of ambient
projection follows from the raw source.

Given noncentrality and the descendant dimension statement,
`endoscopicValue_eq` applies the smaller unipotent comparison to the
original problem. The recursion and elliptic inputs extend equality of the
two coefficients to all unipotent labels by zero off the extended elliptic
domain. Every term of the inner sum then agrees, with its original scalar
and rational component denominator. No assertion about membership of the
rescaled families in the system enters this comparison.

`SystemSelection` chooses endoscopic inner sums on the bounded classes.
With the descendant levels and unipotent raw projection statements,
`SystemData.selection_iff` identifies precisely the same functions as
`MeasuredOrbit.Selection` for the invariant coefficients. In the reverse
direction use the system presentation given by the cover and compare both
invariant presentations with the projected mass. The zero extension is
therefore unique. For sufficiently large sets of places the invariant
coefficient is the weighted sum of any such selection, with finite support
after weighting. `SystemData.eventually_descent` also shows that the same
formula for the ambient endoscopic coefficient is equivalent to equality
of the two ambient coefficients. The implication from the formula to the
equality evaluates both sums at the same rational representatives.
