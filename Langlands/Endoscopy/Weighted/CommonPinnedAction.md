# The pinned Lie factor on the common refined representatives

`Unramified.CommonTwists.Refined` gives one index for each pair consisting
of a rational class and a refining transporter. This module uses the points
of that construction for the ramified Lie factor comparison of Waldspurger
§5.4. The central translation, the toral coordinates and the point above
the original shifted class come from the refinement.

`Refined.full` proves that the full ambient root inclusion is surjective.
The identifications in `DiagramInnerData.Placed` and a bijection of the
root indices of the placed covering and ambient groups turn the inclusion
into an injective endomorphism of a finite set. `Refined.chart` uses this
on the forward elliptic face. The coroot identity and centralizer condition
follow from `small_coroot` and `small_centralizer`. A finite torus match,
splitting, transport and parameter data are inputs, including the equality
of the two extended barred coordinates with those in the common shift.

For any such pinned chart, `lieFactor` evaluates the rational Lie factor
at `J.point c`. Every one of these values is nonzero by `PinnedChart.support`
and `J.toShift.stable_eq`. Agreement of the chart parameter with the lift
modulo the fixed ambient centre gives the neutral root criterion on this
face. Nontriviality of inertia on the projected induced group now implies
nontriviality of the chart multiplier on the integral adjoint torus.

`permutes` uses `J.reps` for the entire rational stable orbit, so the
compact action permutes the original refined indices. `detects` exhibits
an element with nontrivial multiplier and proves that its permutation has
no fixed point. `sum_zero` reindexes the sum by that permutation and
cancels the nonzero difference of the multiplier from one. It applies to
any complex weight invariant under the displayed compact action on
rational orbits. This invariance is a hypothesis for a given weight.
