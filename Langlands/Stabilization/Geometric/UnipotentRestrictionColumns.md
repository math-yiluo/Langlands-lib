# Restriction columns of the source indices

J. Arthur, *A stable trace formula I. General expansions*, §5,
pp. 76–78, uses adjoint restriction for the endoscopic basis and
compatibility of induction with transfer. For the rearrangement in
§10, pp. 139–140, the original-place distributions of the two sums
can be compared in that basis. This module computes their coordinates
from `LeviInduction.resΔ` and `AuxiliaryTransfer.image`. The formulas
are internal consequences of the definitions of induction and projection.

For an auxiliary index $d$, `Reaches` requires stability and a transfer
image equal to the specified basis index in the given part. The
coordinate of `imageVector` at that index is one if it is reached,
and zero otherwise. In the latter case any nonzero vector would have
to be a basis vector at a different index. By linearity, `project_entry`
computes the coordinate of a projection as the sum of the source
coordinates over this fibre. The sum uses finite support and allows
multiple preimages.

`Enlargement.indexFactors` takes the factors already witnessed in a
source index. They agree with those of its realization. The column
of a full-group index is a unit vector if the original factor lies
in the specified part, and zero otherwise, by the two projection
identities for `transferImage`. A proper Levi gives the column of
`resΔ` at that factor by the definition of adjoint restriction.
`Sources.image_column` identifies this column with the coordinates
of the realized product image.

For a proper overgroup, `Sources.image_flagColumn` applies the projection
formula to the column in the overgroup. The quasi-split self contribution
already has the ambient coordinates. These computations do not assume
or prove equality of columns between different Levi data.
