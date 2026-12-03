# The reductive quotient action on the dual Moy–Prasad Lie grades

The dual grade at depth `r` pairs with the Lie grade at `-r`. The comparison
with the smooth model's Lie lattice supplies the lattice hypothesis at the
nonnegative shifted index of `-r`, and multiplication by a uniformizer power
transfers it to `-r`. Left continuity at positive depths comes from the
constancy of integral points on a left interval. Periodicity transfers left
continuity to all real depths, using continuity at `1` when the shifted
index is zero.

The resulting residue pairing identifies the dual grade with the linear
dual of the opposite Lie grade. In the coordinates on that grade, evaluation
is the dot product. The coadjoint action precomposes a linear form with the
opposite Lie action of the inverse group element. Parahoric reduction
preserves inversion, so its matrix on the dual coordinates is the inverse
transpose of the opposite Lie matrix. `moyPrasadGradedDualRepresentation`
therefore uses the contragredient of the reductive quotient representation
at `-r`.

The opposite-depth pairing and the quotient action are from Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
§§13.3.1–4, pp. 470–471.
