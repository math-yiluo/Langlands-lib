# Class masses determined by the invariant test expansion

This module gives the finite sum over simultaneous rational classes used
between Arthur, *A stable trace formula I. General expansions*, (2.4)–(2.6),
and *A stable trace formula II. Global descent*, (1.4). All formulas here
use the selected distribution basis. For a measured row the mass is the raw
coefficient times the measure ratio, divided by the central-unit stabilizer
order. The raw coefficient in (2.4) already includes division by the
rational component stabilizer order. No additional component factor occurs
when passing from rows to classes.

`RawInvariant.SupportedMass` specifies a function on the simultaneous classes
at one label $e$. It is zero at weight zero and agrees at nonzero weight with
every realized measured row over $e$ meeting the outside levels. In addition,
each nonzero entry must have a contributing row in that class. This last
condition fixes the value zero on classes without such rows. It gives
uniqueness, since wherever either function is nonzero, a contributing row
for that function computes both values.

`TestExpansion.classMass` assumes the invariant expansion on admissible tests,
local variation, admissibility of $e$, support of the coefficient forms and
agreement of measured row masses over the semisimple image of $e$.
`TestExpansion.atLabel` supplies a finite sum of row masses. Map its rows
to their classes. This map is injective by the choice of representatives.
Extend the masses by zero outside its image. The image contains only classes
of nonzero weight. For a realized row in that image, agreement identifies its
mass with the chosen one. Outside the image, any such row at nonzero weight
has raw coefficient zero, since otherwise coverage would put the class in
the image. The extension therefore satisfies `SupportedMass`. Reindexing
along the injection shows that its finite sum equals $a_{\rm ell}(e)$.
Only the support of the function needs to be finite.

For a resolved coefficient system `massLabel_of_tests` uses its form support
and the given cover of bounded fibres to construct `MassLabel`.
`liftSum_of_tests` also assumes the unipotent raw projection and applies
`massLabel_iff` to obtain the lift sum for each orbital class with label
$e$. These conclusions are conditional on the test expansion, agreement
and cover. No stabilization of the ambient invariant expansion is assumed.
