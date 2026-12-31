# A determinant-one hull for complex special orthogonal groups

`ClassicalForm.specialGroup` uses the full orthogonal group as the polynomial hull of its determinant-one subgroup. The character formula `inducedCharacterDistribution` uses `IsConnectedRealPoints`, which requires the image to equal the hull. This module gives a second realization of the same group to meet that condition.

For any invertible complex symmetric matrix $J$, `connectedSpace_special` identifies the image of the special orthogonal group in matrix space with `properMatrices J.val`. The embedding into matrix space is a homeomorphism onto this image. By `Langlands.QuadraticForm.component_matrixIsometries` the image is the identity component of the isometries of $J$, hence connected.

`detOneGroup R h` retains the embedding and the involution of the real reductive group $R$ when the image of its embedding is the determinant-one subgroup of its hull. It adds the two equations given by the real and imaginary parts of $\det X-1$. These are polynomial functions because the matrix entries are real-linear complex-valued functions and evaluation commutes with the determinant of the matrix of coordinate functions. For a hull given by a nondegenerate symmetric form, `detOneGroup_connected` deduces `IsConnectedRealPoints` from connectedness of the new hull. Every polynomial vanishing on its identity component vanishes everywhere on it.

`detOnePair` keeps the same split subspace and regular element of a parabolic pair. The Lie algebra depends on the embedded group, and the compact subgroup uses the unchanged involution. The Levi, its zero group, the inducing spaces and the normalized action are therefore definitionally unchanged, as verified by `detOnePair_normalizedInduction`.
