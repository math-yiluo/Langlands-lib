# The regular triple index of a framed Hecke fixed point

Fix a geometric tuple for the Hecke correspondence and the positive Frobenius iterate, and an away frame representing its tame orbit. Suppose the algebra is a division algebra and the away test, with regular support at the auxiliary place, is nonzero at the framed Frobenius. Use the test datum at the Harris place with the chart level equal to the specified hyperspecial subgroup.

`CrystalPeriod.traitPrimitivePoint` takes the twisted point of `traitTestFrame` with the primitive finite Dieudonné source and a choice of coherent duality. In `traitPrimitive_admissible`, the frame comparison and `traitTestFrame_supported` give the two inputs to `traitCMTriple_supported`. This proves virtual admissibility of the triple formed from the framed tuple and this twisted point.

`traitRegularIndex` applies `VirtualAdmissible.index` to this triple. By `traitRegularIndex_eq_iff`, a regular elliptic index is the assigned index precisely when its representative is equivalent to the triple under stable rational, away and twisted conjugacy. The construction here uses the specified frame. It makes no claim about the size of the fibre over an index.
