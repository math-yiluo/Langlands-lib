# The reductive quotient action on the Moy–Prasad Lie grades

At a nonnegative depth, the comparison starts with an integral section
representing a point of the depth-zero model. Evaluating the descended representation at its parahoric
reduction gives the same matrix as evaluating the special-fibre quotient
representation at the reduced section. This uses the factorization through
the quotient morphism and the identification of the rational test with the
affine test over the residue field.

On an integral Lie vector, the differential of the extended conjugation
action gives the generic adjoint action of the section. Its reduction gives
the special-fibre differential of the reduced section. The matrix of this
differential intertwines the projection onto the special-fibre graded
quotient. The projected reduction formula for `moyPrasadGradedLieCoordinates`
thus identifies the rational adjoint action on every representative with the
matrix of the reductive quotient representation.

For real depth `r`, `moyPrasadGradedLieRepresentation` first multiplies by a
uniformizer power to identify the grade at `r` with the grade at the
nonnegative shifted index. Multiplication by this scalar commutes with the
adjoint action, so the coordinates and the scheme representation at the
shifted index give the comparison at `r`.

This formalizes the comparison of the integral and algebraic actions in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
§§13.3.1 and 13.3.4, pp. 470–471.
