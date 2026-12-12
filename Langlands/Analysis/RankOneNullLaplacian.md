# The quadratic operator in rank-one null coordinates

`rankOneNullBilinForm` is the polarization with opposite-root
pairing \(c\) in the coordinates \(uE+vF+yH\) of an
\(\mathfrak{sl}_2\) triple. When \(c\ne0\), it has dual basis
\(c^{-1}F,c^{-1}E,(2c)^{-1}H\) for the coordinate basis \(E,F,H\).
The coordinate pairings verify the duality and nondegeneracy.

`bilinFormLaplacian_rankOneNullBilinForm` contracts the Hessian
with this dual basis. The derivatives along the three coordinate
curves give the corresponding Hessian entries. Symmetry of the
second derivative adds the two mixed entries to give
\[
(2c)^{-1}(4\partial_u\partial_v+\partial_y^2).
\]
This is the constant quadratic operator associated with the form
in `Sl2InvariantFormCoordinates`, expressed using the wave operator
in `RankOneNullCoordinates`.
