# Joint finite levels in the adelic cover

`KPTraceCoverData.traceJointLevel` is the image of `kpJointLevel` under
`traceFiniteMap`, which discards the infinite coordinates and passes to
the adelic cover. This construction relates the fixed spaces used in
`traceLevelSmoothing` to the topology of the finite adelic cover.

`traceJointLevel_nhds` assumes that every finite place outside the selected
set is tame. For any open local subgroups at the selected places the image
contains a neighborhood of the identity relative to `kpFiniteAdelicCover`.
Compactness of the local subgroups is unnecessary here.

At a selected place take the open set corresponding to the given subgroup
under the local homeomorphism from the twisted model. At each remaining
finite place take the lifted level, open by the tame splitting. At infinity
use neighborhoods of one on which projection is injective. These conditions
give an open box in the restricted product whose image is open under the
quotient map. If the image of a point in the box lies in the finite adelic
cover, its infinite coordinates project to one, so they are one. Thus the
finite map agrees with the quotient map at this point. Finally,
`kpOutsideLevel_mem_of_singles` removes the selected coordinates one at a
time by multiplication by inverse singletons, leaving an element of the
outside level. This proves membership in the joint level before taking the
image.
