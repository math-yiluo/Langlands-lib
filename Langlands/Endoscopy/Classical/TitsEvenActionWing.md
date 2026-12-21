# The pinned action in wing coordinates

The completed cuts fill all $m+1$ axes. `wingPos` identifies two copies of
their cells with the split coordinates by sending the second copy to the
reversed positions. In this order the GL part of the split Levi has matrix
`diag x`, with the inverse transpose on the opposite cells.

For a wing root $w$, the columns of `wingBasis` in that order are the
transported vectors of `EvenOrthogonal.Wing.basis`. Indeed the hyperbolic
vectors off the middle plane are unchanged, and on the plane the two
columns have first entry $1/2$ and second entries $1/(2w)$ and $-1/(2w)$.
`wing_matrix` expands the image of each such vector in the wing basis,
using the matrix of the rational isometry in that basis. For the chart
this matrix is `diag x` by `EvenSignedLift.wing_diag`.

It follows that the chart element times the wing basis matrix equals the
wing basis matrix times the split GL part. Applying this equality to both
charts and using `gl_intertwine` proves conjugation by
$W(w')N(a)W(w)^{-1}$ in `wing_conj`.
