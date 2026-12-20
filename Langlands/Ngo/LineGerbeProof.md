# Local objects, arrows and stabilizers in a line frame

`lineGerbe` proves `LineGerbeStatement` on the presentation by the adjoint
action on the regular open twisted by a line bundle.

For `SmoothSectionOrbit.local_translate`, pull back the smooth surjection
from the group times the parameter scheme along the regular field. The
projection to the group translates the section to the given field. Its
parameter is forced by invariance and the section identity. Applying this
twice gives `SmoothSectionOrbit.local_conjugate` on a composite smooth
surjection. The second translating element times the inverse of the first
carries the first field to the second.

`Hitchin.SquareAction.gerbePresentation` works in an open neighborhood
carrying a frame of the given line bundle. Apply the untwisted section to
the parameter in that frame and use the inverse field chart to obtain a
lift. The inverse image formula for the regular open puts the lift in the
twisted open. For two lifts, the same formula gives two untwisted regular
fields whose parameters agree by equivariance. The preceding smooth cover
provides an arrow between these fields. The action chart transports that
arrow back to the twisted fields.

Invariance of the characteristic map and the open pass through the line
charts. The twisted group inherits affineness, smoothness and commutativity
by `GroupDilation`. The band calculation is `IsRegularOn.twist`.

Finally, for a pinned form, `twistedRegularOrbit` gives the smooth orbit
cover and `regular_stable` gives stability under dilation. The isomorphism
and scaling identities of `KostantPair.Centralizer` give regularity and
compatibility of the initial evaluation, yielding the assertion for the
three associated schemes of any line bundle.
