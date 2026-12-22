# The split orthogonal plane in the middle block

In a self-dual grading of the split even orthogonal group, the middle
block can be a single hyperbolic plane. The diagonal torus of this plane
provides an extra split direction. This is an internal calculation for the
classical parabolics of AGIKMS §§1.1–1.3 in the matrix normalization of
`ArchimedeanForms`.

`ResidualPlane lab` specifies a self-dual labeling and one axis `a` such
that the zero fiber consists of `a` and its distinct reverse. In even
dimension `nonempty_of_even` extracts such a choice from the residual
plane condition of `ArchimedeanClassicalLevi`. The direction attached to
this choice is diagonal with weights 1 and −1 on these axes and zero
elsewhere. `PreservesAxes` tests the vanishing of both off-diagonal
entries of the middle block.

For a `FlagPair` with the Lie equation for the symmetric antidiagonal
form, `direction_mem` puts this direction in the split part. Indeed, in a
block diagonal Lie element the form equation makes both crossed entries
zero, so the element commutes with the direction. By `mem_levi_iff`,
Levi membership is equivalent to block diagonality together with
`PreservesAxes`. Commutation with the displayed direction separates the
two axes. Conversely, every split element is diagonal and has equal
entries on each other block by the paired-entry calculation in
`ArchimedeanFlagLevi`. Finally `mem_induction_iff` gives block upper
triangularity together with the same axis test, since the diagonal
projection in `ArchimedeanFlagInduction` leaves the middle block intact.
