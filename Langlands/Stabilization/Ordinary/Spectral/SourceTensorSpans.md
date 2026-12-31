# Cofinal tensor criteria for the two comparison spans

These sufficient conditions combine the separation of Arthur, *A stable
trace formula III. Proof of the main theorems*, §4, with the local
removal of restrictions in §5, especially Corollary 5.2, pp. 71–73.
They are formulated for the projected tests of a site in a discrete
induction diagram.

Fix a level $L$, a radius $t$, an infinitesimal label $\nu$ and a finite
set of places $V$. A `TensorRefinement` gives a compatible refinement
$M$ containing $V$, a realization of products in its test space, and
`ProductDescent` for the label and radius. The finite local maps must
lift all tests at the places in $V$ and the unit at the other places
of $M$. The predicate `Transport` requires a common choice of spectral
representatives and `FiniteTransportAt` for all tests in the specified
restricted subspace.

`Radii.DifferenceTensors` requires, at each label of height $t$, the
source level hypotheses outside some finite set $E$ and such refinements
with transport for the difference for every $V$ containing $E$ and the
places of $L$. `Radii.StableTensors` uses transport for the stable form
on the restricted unstable subspace. It also requires the description of
the unstable kernel by regular stable rows at the original level, the
orbital fibre hypotheses at the new level and `ExtendsRows` between them.

`DifferenceTensors.span_eq_top` and `StableTensors.spans` prove that the
difference span is the whole space and the stable span contains the
unstable subspace, respectively. For a test $f$ apply `TensorLevels.coverage`
to the singleton family to choose $V$. On the refinement supplied at $V$,
the enlarged test belongs to the product span. In the stable case
`ExtendsRows.unstable` shows that the enlarged test itself is unstable,
so no instability condition on its individual summands is needed.
`ProductDescent.mem_differenceSpan` and `ProductDescent.mem_stableSpan`
then give the conclusions at $L$. These implications leave descent,
transport, and the local and orbital input to the criteria as hypotheses.
