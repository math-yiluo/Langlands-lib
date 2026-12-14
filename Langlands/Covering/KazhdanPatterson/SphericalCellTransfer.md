# Transport of spherical determination across a central convolution map

`IsSphericalCellTransfer` says that a linear map on functions restricts to a
surjection between the indicated spherical Hecke spaces and respects their
convolutions modulo the respective central images.

Suppose a set of representatives containing the identity gives generators
of the ordinary compact corner of the source. Assume each representative
supports a central cell function of nonzero value that transfers to another
such cell function. On the target take two admissible representations with
the given central action and a line of fixed vectors. If their compact
corner characters agree at the target representatives of these transfers,
`IsSphericalCellTransfer.corner_eq` gives agreement at every target
representative supporting a nonzero central cell function.

Indeed, pull `commonSphericalScalars` back by the restricted transfer.
The criterion `mem_commonSphericalScalars_iff` puts the chosen generators'
cell functions in this subspace. Rescaling the one at the identity gives
the unit. Multiplicativity and `commonSphericalScalars_mul` give stability
under convolution by the chosen functions. Thus
`sphericalCell_eq_top_of_adjoin` gives the entire source, and surjectivity
gives the entire target. Apply the same criterion in the reverse direction.
This argument permits different nonzero normalizations on the two sides.
