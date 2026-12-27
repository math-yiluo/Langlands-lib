# Separating finitely many orbital germs

This is a consequence of the localization and topology in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.2, pp. 120–122. It addresses the passage from one support
to a finite family, as needed for the target of I.5.7.

`TestStages.diagonal` assumes a presentation by Fréchet stages with
continuous orbital coordinates and the final topology criterion for
linear maps to the orbital quotient. Under these hypotheses any diagonal
multiplier preserving the set of orbital transforms acts continuously
on the quotient. Separation by the coordinates gives linearity. On
each stage, every coordinate of the new transform is a constant
multiple of a continuous coordinate. The continuity criterion of
`ArchContinuity` applies on that stage, and finality and descent
give the result on the quotient.

`TestStages.cutoff` applies this to a test cutoff. The cutoff equals
one near the prescribed support, so the difference from the original
test is supported away from it and its orbital germ vanishes.
`TestStages.partition` assumes that each piece has a neighborhood of
orbital indices whose complement is a neighborhood for every other
piece. Cutting off to these neighborhoods gives continuous selectors.
`GermPartition` records these selectors together with cutoff hypotheses
for each piece and for the supremum of the filters on the joint support.

`GermPartition.restrict` descends the identity to one piece. `insert`
descends its selector in the opposite direction. They descend through
the **closures** of the vanishing germ subspaces by continuity. By
`Cutoffs.localize_eq` in [ChamberLifts](ChamberLifts.md), restricting
after insertion gives the original class on that piece and zero on
the others. For a finite family, the sum of the selected transforms
agrees with the original in every germ, hence in the joint germ.
`equiv` is the resulting continuous linear equivalence between the
joint localization and the product, including the empty product.
