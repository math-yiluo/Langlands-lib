# When MAN exhausts an even orthogonal flag stabilizer

For the normalized even orthogonal groups of `ArchimedeanClassicalGroups`,
let the labels be opposite on coordinates paired by the form. The split
model allows real and complex coefficients. For the model with anisotropic
middle plane, the scalar involution must act trivially. These are the
matrix coordinates for the even orthogonal cases of AGIKMS §§1.1–1.3.
The results below use the smooth real reductive induction subgroup MAN.

`ExceptionalFlag` means that the form is split and the zero fiber has
exactly two elements. `orthogonal_levi` and `orthogonal_induction` identify
the Levi and MAN of the full orthogonal group by block diagonality and
block upper triangularity, respectively. In both tests determinant one is
required precisely in the exceptional case. The proof applies the scalar
split calculation in `ArchimedeanClassicalLevi` off that case and the
paired determinant test of `ArchimedeanResidualDet` in it.

`ambient_specialFlag` identifies the parabolic pairs under the open
inclusion by their common regular element. Thus `special_levi` and
`special_induction` follow by restriction to the determinant-one group.
They give the two block tests there without any exception.

When the labels are monotone, `special_induction_shape` and
`orthogonal_induction_shape` express the tests using the general linear
flag stabilizer. In the exceptional case the two middle labels coincide
by monotonicity and self-duality. The compact reflection exchanging these
coordinates preserves the flag and has determinant −1. The theorem
`epsilon_exception` exhibits it outside MAN. Consequently
`orthogonal_induction_all_iff` gives a necessary and sufficient condition
for MAN to be the entire stabilizer in the full orthogonal group.
