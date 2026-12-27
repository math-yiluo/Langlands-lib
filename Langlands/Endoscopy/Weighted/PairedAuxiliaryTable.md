# Base and transverse contributions on the paired interval

`PairedCut.Table.base` places a common complex mass $m$ at the two
base subsystems, with zero on every other subsystem. In
`PairedCut.Table.transverse`, fix an outside root $j$ of the second
datum, the corresponding first root, and a common scalar $z$. Retain
the same bottom masses. On each side use `transverseTable` with the
value $z$ times the length of the corresponding projected coroot. Thus
away from the base, the value is zero unless the subsystem contains
the specified root and its relative space is one-dimensional. These
are the shapes of ordinary contributions from a constant height and
a single segment, respectively. The comparison here takes the common
mass and scalar as inputs.

For a subsystem admitted by a nonbottom Levi, uniqueness of the
admitting Levi rules out the base subsystem. Ellipticity of the
subsystem identifies its fixed flat with that of the admitting Levi.
`InvariantCut.transverseTable_at` therefore computes the dimension
condition using the Levi alone.

`matches_base` uses stable vanishing away from the bottom. To prove
`matches_transverse`, identify the second interval with the first and
use `flat₂` at the Levi and at the base. This puts both relative spaces
and both projections in the same Euclidean coordinates. Unless the
relative dimension is one and the Levi contains the indicated root,
both tables vanish on all its admitted subsystems, since those
subsystems are contained in the Levi. In the remaining case the two
single-root formulas satisfy `PairedInterval.auxiliaryAt_coroot`, so
`matches_auxiliary` gives the comparison with the relative lattice
index. At the bottom both proofs use the common mass.

`Removable` means stable matching with nonzero first bottom mass.
For $m\ne 0$ both shapes are removable. `removable_productList`
extends this property to a finite list, using stable matching of
products and multiplication of bottom masses from `PairedConvolution`.
The empty product is the base table of mass one.
