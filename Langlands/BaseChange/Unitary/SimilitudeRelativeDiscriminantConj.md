# Relative discriminants on regular Levi fibres

`SimilitudeModel.relativeDiscriminantAbs_eq_of_blockConj` proves equality of the relative absolute discriminants of two elements of the same standard Levi that are conjugate by a block-diagonal frame. It applies to the geometric frames of the ordinary Levi fibre.

Multiplication by a block-diagonal matrix on either side commutes with the projection onto off-block entries. The entrywise proof uses the vanishing of every product term whose intermediate coordinate is outside the block of the multiplier entry. Conjugation by the frame therefore intertwines the off-block projection and the adjoint operator defining the relative discriminant. Invariance of the determinant under linear conjugation proves the result with the normalizing absolute value and square root already in `relativeDiscriminantAbs`.

The determinant is the relative discriminant factor in the orbital descent formula of Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), Lemma 2.12, pp. 267–268. The proof uses the matrix-algebra operator of `SimilitudeConstantTermDescent` directly.
