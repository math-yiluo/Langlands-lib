# A rational shifted class from finite torus coordinates

In the passage to Lie orbits in Waldspurger §5.4, the parameter of the
source must use the same toral coordinates as the transfer factor.
`DiagramTorusMatch.FiniteShift` records a rational barred representative,
the ambient central element and its transport, together with the parameter
relation for the given source element. Its barred point and central
coordinate are fixed by the finite match.

`DiagramInnerData.second_coordinates` cancels the inner identification
with its inverse on the derived lattice and on the barred central lattice.
Scalar extension commutes with the two coordinate maps by linearity on
pure tensors. It preserves regularity because every root value maps to
its image under the field embedding. In `geometric_splitting` the finite
splitting and any geometric splitting give equal images under
`secondToFirst`. Injectivity then identifies all three output coordinates.

For a quasi-split barred derived group and a rational element in the
specified source class, `exists_finiteShift` applies `diagramLieParameter`
and rewrites its realization using this coordinate equality. Nonemptiness
of the barred class gives a representative, and `diagramLeviShift` supplies
the transported central element. `FiniteShift.exists_origin` uses
`diagramInnerClass` to obtain a rational point on a quasi-split covering
group. Given any rational point of that class, `FiniteShift.shifted`
constructs the corresponding `ShiftedClass` with that point as origin.
