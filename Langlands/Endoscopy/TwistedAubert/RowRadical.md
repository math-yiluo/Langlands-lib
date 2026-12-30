# Factoring the row radical by the inversion subgroup

This is a matrix calculation for the comparison of geometric lemma and intertwining integrals in AGIKMS §4.3, pp. 84–86. Let `w` be the minimal permutation of a row assignment from a block shape `B` to a block shape `C`. Write `N` for the unipotent radical of the row parabolic and `H` for its intersection with the conjugate by `w` of the source parabolic, using permutation matrices. Let `U` be the inversion subgroup of `w`.

`inversion_row` uses minimality on the row side. An inversion has its endpoints in strictly increasing rows, since the inverse permutation is increasing on each row. Thus `U` lies in `N` by the matrix entry criterion for the radical.

`positive_iff` identifies `H` inside `N` with the part of the positive factor of the upper unipotent group that lies in `N`. In one direction the conjugated matrix is upper unipotent. Conversely, to prove vanishing below the diagonal after conjugation, separate entries with indices in distinct source blocks from entries within a source block. The former vanish by the parabolic condition. For the latter, minimality on the source side preserves the index order, so upper triangularity already gives vanishing.

`radicalChart` restricts the upper unipotent factorization to a homeomorphism `H × U ≃ₜ N` given by multiplication. For a radical element the inversion factor lies in the radical, so removing it on the right leaves the positive factor in the radical as well. The inverse is the restriction of the continuous upper unipotent factorization map. No measure normalization is part of this homeomorphism.
