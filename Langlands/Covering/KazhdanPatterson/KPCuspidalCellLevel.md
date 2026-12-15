# Cuspidal projection at a fixed local level

`KPTraceCoverData.HasCuspidalCellLevel` specifies a tuple and a uniformizer
of order one at a tame place of a number field. The tuple has the given
Satake parameter and realizes the local component of the given cuspidal
realization after pullback to the finite completion. The completion
isomorphism is continuous in both directions for the field model.

For this choice of data, the conclusion is `KPCellProjectionAtLevel` written
out on the two competitor sets. Only the subsets having nonzero fixed
vectors at the cell level downstairs and its lift upstairs must be finite.
The interpolated pair then matches orbital integrals and gives the two
trace prescriptions of `IsKPFiniteCellProjection` simultaneously on the
entire sets, with the same tests for all Haar measures.

`hasCuspidalCellProjection` applies `tameSeriesTransfer` from
`KPTameTupleLift` to discharge the character transfer hypothesis of
`hasCuspidalCellProjection_of_transfer`. The required coprimality follows
from Mezo's first assumption in the given rank greater than one.
`HasCuspidalCellProjection.atLevel` retains the component, tuple and
uniformizer and applies `kpCellProjectionAtLevel_of_finite` to the finite
projection conclusion. Combining these two steps, `hasCuspidalCellLevel`
applies to any member of the spherical cuspidal family at a tame place
outside the exceptional set, given continuity of the completion
isomorphism and its inverse. The finiteness of the subsets at the two
levels remains a hypothesis when choosing tests for specific sets.
