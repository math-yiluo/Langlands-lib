# Localization on the local orbital quotients

This module specializes the [supported sum](SupportedSum.md) to the
[local simultaneous diagram](../SimultaneousTransfer/LocalDiagram.md).
Its inputs are modeled on the common class neighborhoods of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.7–8 (pp. 132–138).

## From points to cutoffs

`LocalFamily.GeometricParameters` supplies a continuous invariant parameter
on the source and stable parameters downstairs on the relevant and irrelevant
spaces. Matching points have the same value, symmetries preserve the value,
and `TargetLevi.Aligned` requires agreement between a common regular element
of a Levi and the ambient element. These conditions are on points. The
proofs pass them to the orbital quotients as follows.

* For a change of auxiliary spaces, `transition_cut` evaluates the changed
  test at a lift and chooses a corresponding lift on the other space. The
  two indicators agree there, so multiplication by the transition weight
  commutes with cutting. `transition_respects` descends this identity for
  any quotient map inducing the given change on tests.
* For stable restriction, `TargetLevi.respects` evaluates on the common
  regular set. The ambient and Levi evaluations agree by the restriction
  formula. Their cutoff factors agree by alignment. Stable separation then
  gives equality of the two quotient classes.
* `chart` uses the full parameter space as its closed locus. The matching
  condition supplies the [row cutoff identity](Transpose.md) with no extra
  condition on cuspidal classes.

## Consequence for distributions

`cuts` gives the compatible actions on the diagram. `respects` proves the
required commutation for each component of any transfer satisfying the
matching rows. Given the descent laws and `NonarchimedeanStatement` of
I.4.11(i), `decomposition` then gives a matching map for which the sum of
supported transposes is onto and the kernel under `pack` is precisely
[the three families of relations](Equations.md). Coverage comes from the
local family. Injectivity and the image on test classes come from the
simultaneous statement.

The field is nonarchimedean of characteristic zero. The assertion uses a
finite subset of a zero-dimensional Hausdorff parameter space, a finite
enumeration of the elliptic data, finite automorphism images and a finite
equation type. Support is on the source fibers and on the inverse images of
the target fibers upstairs as in [Localization](Localization.md).
Specialization to a stable semisimple class requires realizing those fibers
as the specified class and its corresponding unions. Measures here are fixed
as in I.5.8.
