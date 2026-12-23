# Extensions for the two reordering integrals

The change of order in Step 5 of the proof of AGIKMS, Theorem 6.5.1,
uses an extension both before and after the change. This module derives
the corresponding tests for a pair of packet columns. The construction
uses the marked integral comparison in `IntegralMark` and the tensor
description of the middle inductions in `PacketImages`.

Suppose the left reordering family is identified at the mark with the
left integral of `J : MatchedReorder z π`. Write `X` for the extension
on the inducing space of the first series and `L` for its left Levi
coordinates. On the translated series, `Series.rightLevi` uses the
composite of `X`, `L` and the inverse of `J.Φ`. At the identity the map
of induced sections is pointwise, so applying `J.Φ` cancels its inverse.
`Mixed.IntegralDiagram.rightMark` uses this composite to supply the
right Levi coordinates. The other data in `Right` identify the target
parabolic, lift representative, measure and scalar, and put the marked
character in the initial region.

For the middle inductions let `l` and `r` give the two target evaluations
at the identity in the inner tensor coordinates. Assume that for every
pure tensor the left evaluation after applying the standard GL twist to
the first factor equals the right evaluation followed by `J.Φ`.
`TensorImage.extension_eval` extends this equality by linearity and uses
`middle_map` to evaluate the middle identification on any section.

`PacketSeries.Columns.integralTests` combines these two extension identities
with `Mixed.IntegralDiagram.tests` for a closed source Levi. It works for
any maximal arrow and maximal identification. It requires the coordinate
formulas for `l` and `r` and the pure tensor identity, independently of the
choice of those maximal maps.
