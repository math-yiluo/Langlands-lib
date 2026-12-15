# Computing the two triangular minors

`Langlands.RealReductive.cartanFlagDiscriminant` proves `CartanFlagDiscriminantStatement`. For any chosen columns, if each image equals a scalar multiple of its basis vector modulo strictly higher weights, replace all unchosen columns by identity columns. The resulting operator is upper with diagonal associated graded. Its determinant is the product of the selected scalars by `IsUpper.det_gr`.

Apply this observation first to $T$ on positive indices. For the negative indices, the graded map of $T^{-1}$ is the inverse of the graded map of $T$. Since the opposite character is the reciprocal by `cartanRootCharacter_neg`, the diagonal coefficient of $1-T^{-1}$ at the opposite index is $1-\chi_i$. Reindex the two products by the gallery order and its opposite enumeration.

The image of the positive enumeration in the space of labels is a Cartan positive system. Indeed, each root occurs, separation excludes zero evaluations, and positivity is preserved under addition whenever the sum is a root. Uniqueness of nonzero labels allows the product in `weylDiscriminant_eq_rootProduct` to be reindexed by the same enumeration. Taking norms and using $|1-z^{-1}|\,|z|=|1-z|$ for each nonzero character value gives the asserted identity.
