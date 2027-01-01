# From compact levels to the ordered test geometry

`orderedCriteria` assembles the support, descent, lifting, image and deep
character comparisons with the character identity `Jacquet.deepTranslate`.
These implications apply to every ordered cut system of the indicated
universes.

`outerRadicals_of_cosets` extracts a level in the identity component from
`CosetDescent`. Apply the ambient clause to the zero Levi test, which is
supported on either component. The resulting level lies in the identity
component even though there are no nonzero values of the test. This is
the second alternative in `OuterRadicals`. Its use in `SwapDescent`
relies on exhaustion of the radical by conjugates of the level.

For `testGeometry_of_cosets` the same descent condition, combined with
the deep coset expansion, gives the orbital comparison and compact
averages for a common family of test lifts. The remaining data are group
matching, measured descent, Levi matching and the grid span.

`testGeometry_of_weights` derives the two matching conditions from the
group and Levi charts using `orderedMatching` and `orderedOrbital`. It
also converts the finite weight comparison to `CosetDescent` using
`orderedWeights` and `orderedStrict`. The deep coset expansion comes from
`Jacquet.DeepLevel.deepCosets`. The strict orbit comparison and rational
matching theorem are explicit hypotheses.

`testGeometry_of_projection` uses the same group chart both for
matching and for `orderedProjection`. The latter supplies the grid span
from the simultaneous image theorem, reverse coverage of source tests,
density of scaled diagonal rows and generation of the projected image by
the pure classes in that image. Measured descent and the finite weight
identities are still required.
