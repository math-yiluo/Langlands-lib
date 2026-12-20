# Quadratic determinants including the one-dimensional rows

For a shape `s`, `Negative s` indexes exactly the orthogonal planes
and the lines of sign $-1$. Take a family `F` of auxiliary CM fields
indexed by this set, as supplied over a totally real base by
`Family.exists_split`. Restriction along `planeIndex` yields `F.planes`
for the construction of the plane characters in `Family.globalize`.
The lines of sign $-1$ have fields of their own in the same disjoint family.

`F.rowDet` uses the quadratic Artin character of the assigned field on
each negative row and the trivial character on every other row. In
particular a symplectic row has trivial determinant. Each character
squares to one and `rowDet_real` gives the exact completion formula
required by `RealDeterminants`, using `AuxiliaryField.determinant_real`.
These are determinant data for the prescription in `ProductGlobalization`.
No cuspidal labels or marked endoscopic images are assumed in defining them.

## The product and the binary case

The local calculation `AuxiliaryField.determinant_unramified` identifies
the ramified rows at a finite place with the fields in the family ramified
there. Disjointness leaves at most one. `productDet_unramified` evaluates
`F.productDet` on local units. If one row ramifies, all other factors are
one on every unit, so unramifiedness of the product would force that row
to be unramified as well. Conversely, unramifiedness of every row implies
that of the product. This gives precisely the exceptional set `F.exceptional`
independently of any choice of weights.

The selected prime of each auxiliary field belongs to its ramification
set by `AuxiliaryField.p_mem`. Thus even one negative row forces the
product to be nontrivial. If `s.NO = 2`, `Shape.DiscreteSeries` gives
`s.eta = -1`, so the row signs cannot all be one. This proves the
nontriviality required by the binary clause of `Prescribed` for these
determinant data.
