# Lifting a based identification to the complex dual

`dualComparison` proves [DualComparisonStatement](DualComparison.md), the
passage to the complex groups underlying the common $L$-group in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.11 p. 16.

Given $e:D\to E$, swap the two maps and invert the index equivalence to
obtain a map of the dual root data in the opposite direction. Take its
inverse and use `splitDatumEquiv` at each end to express this map on the
pinnings of the Chevalley models. The identification of simple indices
shows that `SplitPinning.isoOfRootDatumEquiv` applies. Its character formula
on the inverse torus isomorphism, evaluated on the canonical characters
`charOf`, gives the desired pullback on the forward isomorphism.

The pullback determines the torus map since those characters exhaust the
character lattice. Together with the permutation of indices this determines
the pinned isomorphism by `SplitPinning.Iso.ext_torus_index`. The pullback
rule composes by associativity. The pinned lifts defining `dualPinnedAction`
satisfy the rule by `splitOuterTorus_char`, so uniqueness applied to two
composites proves the equivariance identity.

Finally evaluate every character on the image of a torus section with
`gmPoints_charOf`. The pullback yields precomposition on the character
coordinates. The square for the inclusion of the pinned torus transports
this formula to complex points of the full dual group.
