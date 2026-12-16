# Local differences in the realization used for fixed points

For an admissible triple, `VirtualAdmissible.atPeriod` transports the
hypotheses along a period equality. The definition of `periodExtension`
keeps the field and the Frobenius, so the entries can be used unchanged.

`VirtualAdmissible.reference` selects a virtual reference of the rational
type when the algebra is a division algebra. It applies
`harrisKottwitzRegularVirtualReference` using the actual twisted entry as the
auxiliary norm and lattice witness. The away entry does not affect this
norm.

`VirtualAdmissible.primitive_differences` applies to any such reference.
`harrisKottwitzVirtualAwayDifferences` gives a family of changes with finite
support away from the residue prime. At that prime the proof specializes
the construction of `harrisKottwitzVirtualAtPDifferences` to
`fixedPointDieudonne v`. The coherent dual of `primitiveSource` gives the
alternating frame for the polarization. The initial comparison and
`nonempty_frame` give a spanning Frobenius frame. The resulting local change
from `exists_atP_change` and the away family give `VirtualReference.Differences`
for this specified realization. This result makes no assertion that the
local changes lift to one rational change.
