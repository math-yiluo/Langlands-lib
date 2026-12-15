# The Cartan coordinate determinant

`Langlands.RealReductive.cartanCoordinateJacobian` proves `CartanCoordinateJacobianStatement` using `cartanToralFrame` and `splitFrameJacobian`.

Separation of root labels identifies the zero-weight space with the zero root space. Choose the adapted toral basis $c$ and its labels $s$, and use this basis as the zero-weight block in the split basis. The negative rows have the projected form required by the determinant formula. The positive principal block evaluates the given $S_i$ at the enumerated positive root vectors.

Consider the block that remains after the negative indices are removed. A label selecting a root vector $b_l$ gives a row vanishing on positive vectors by strict weight increase. On $c_j$ its value is the $l$-th coordinate of $T[c_j,b_l]$, since the negative projection kills $c_j$. By duality this picks out the diagonal entry of $T$ at $l$ in the matching column, and gives zero elsewhere.

A label selecting a functional gives a central basis vector. Its column vanishes on the positive parameter rows by assumption. The root rows vanish there by the preceding calculation. On the other functional rows the central restriction and duality give zero off the diagonal and the selected scalar on the diagonal. Thus each toral index meets the row or column condition of the split determinant formula, and the product of its diagonal entries is the stated product of selected scalars.
