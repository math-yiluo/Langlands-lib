# Rectangular coordinates for a cut in a complex box

`complexRealCoordinates` identifies a finite product of complex lines with
the product of the real and imaginary coordinate lines. A closed box is
the inverse image of a product of closed real intervals under this
homeomorphism.

`complexBoxSlice` replaces the bounds in one real or imaginary coordinate.
`exists_complexBox_rectangle_coordinates` separates the complex coordinate
containing the chosen cut. For a cut in an imaginary coordinate, multiplying
that coordinate by \(-\mathrm i\) carries the cut to a real coordinate.
The proof identifies the bounds in all other complex coordinates with a
compact parameter box. The remaining perpendicular bound gives the imaginary
interval of the rectangle.

`exists_cauchy_split_near_complexBox_face` and
`exists_block_matrix_split_near_complexBox_face` apply the rectangular
splitting theorems to the face in these coordinates. Pulling back the open
neighborhoods and the analytic factors gives the corresponding splittings for
the adjacent slices of the original box.

`exists_cauchy_split_family_near_complexBox_face` intersects finitely many
pairs of neighborhoods to split a family of functions simultaneously.
Including the zero function ensures that the intersection of the two opens
lies in the original domain even for an empty family.
