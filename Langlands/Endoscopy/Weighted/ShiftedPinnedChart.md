# Pinned comparison for a shifted class

A [shifted class](ShiftedRefinement.md) fixes the rational point on the
covering Levi and the barred coordinates over a separable closure.
`ShiftedClass.PinnedChart` describes a finite chart of this same class.
It gives the torus match on the [inner diagram](DiagramInnerCoordinates.md),
coroot and centralizer hypotheses for the [Levi](DiagramInnerLeviRoots.md),
a pinned splitting on the chosen rational point, and the inputs to
[pinned Galois transport](DiagramPinnedTransport.md). It requires the
derived coordinate $u(x)$ and the first central component of $v(y)$ to
extend to the two given barred coordinates. Existence of these data for
a particular class is a separate question.

`PinnedChart.target` constructs the [Lie target](CoveringLevi/PinnedLieTarget.md) using
the covering Levi roots and the action obtained from the matching torus
morphism and the parameter test on simple coroot orbit sums.

* `extend_baseChange` and `extend_toral` commute extension of scalars
  with a lattice map and with evaluation on a character. On pure tensors
  the latter uses preservation of the integral pairing under the field
  embedding. Additivity proves both equalities on arbitrary tensors.
* `point` applies these identities to the derived and central terms of
  the barred coordinates and then to the inner identification. It
  identifies the actual toral points. Thus `origin` places the given
  rational base point in the stable class used by the Lie factor.
* `barred` identifies the finite barred action on restriction with the
  star action of the original barred pinning.

Given a [pinned alignment](CoveringLevi/PinnedAlignment.md) and a
presentation of the shifted orbits,
`CoveringLevi.PinnedAlignment.ofPinnedChart` constructs the
[shifted match](CoveringLevi/PinnedAlignment.md) with the identity identification
of barred automorphism groups. The presentation refers to the very vector
read from the aligned representatives.
