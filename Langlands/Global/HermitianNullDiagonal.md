# Rational points in the null-vector stabilizer

For a finite-dimensional rational algebra with involution $\sigma$ and a
symmetric coefficient $a$, `frameNullDiagonal` extends an isometry fixing
$(0,1,0)$ to the real numbers and the finite adeles. Its range is the inverse
image of the ambient diagonal under `frameNullInclusion`. Indeed,
`extendFrameUnitary_extension` identifies the two extended actions on rational
vectors. If both extensions fix the middle vector, injectivity of
`frameDiagonal` shows that the original isometry fixes it too.

For $a$ a unit, `mem_rationalFrameNull_iff` characterizes this subgroup in
`adelicFrameNullChart`. Each of the three coordinates must belong to its own
rational diagonal, with no further constraint. The three maps are
`frameLineDiagonal` for line isometries, `frameShiftDiagonal` for translations
in the algebra and `frameSkewDiagonal` for translations in the skew subspace.

This follows from the explicit coordinate formulas in `HermitianNullCoordinates`.
The images of the first and third standard vectors commute with extension of
scalars. So does the correction $\frac12\sigma(p)ap$ in the skew coordinate,
since the two charts use the image of the same rational half. Conversely,
given rational preimages in the three factors, the inverse rational chart
builds an isometry. Its extensions have the prescribed coordinates, so
injectivity of the adelic chart identifies them with the given pair.
