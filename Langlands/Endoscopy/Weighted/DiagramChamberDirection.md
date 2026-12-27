# One chamber for four absolute sections

For the normalization comparison motivated by Mœglin–Waldspurger I.6.3 (13),
the two normalizer ratios in the reflection argument must use a common
change of positive roots. This module derives that change from a first
root and the actions on the absolute sections.

`SignedAction.Words.Sections` pairs the outer and inner projected sections.
The labels of the inner section are taken in the torus conjugated by the
inverse of the discrepancy element. `Sections.words` uses the two Weyl
lifts in `atChamber` and retains the identity for the cochain ratio.

`Direction.fromSections` takes a first root over the indicated positive
direction and an action inducing the coreflection of its barred root.
`first_chamber` supplies a single integral chamber. Applying `words` to
the geometric and dual sections there gives the two ratios required by
`Direction.ofFirst`. Membership of the direction follows from the first
root and the norm evaluations, allowing inversion on the dual side.

`Sections.point` and `Sections.negative` use the single inversion and the
fixed direction of the adjacent chamber. Its sign at that direction is
unchanged, so the original coroot formula suffices. The point constructor
requires a reflection block with its word parameter. The negative
constructor requires the specified longest and corner matrices. Both
require trivial action of this reflection on scalars. These local inputs
are separate from the common chamber construction.
