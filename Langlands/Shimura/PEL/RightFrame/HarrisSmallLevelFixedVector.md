# Vectors fixed at a small Harris level

`AlgebraInvolution.exists_smallLevel_fixes_of_isSmoothVector` takes a smooth vector in a
representation of the finite adelic similitude group of a nonzero finite-dimensional rational
algebra with involution. An open stabilizing subgroup contains the subgroup
`(inverseOpposite U.obj).subgroup` for a small opposite level `U`, by
`SmallLevelGaloisTower.exists_inverseOpposite_le`. Restricting the subgroup that fixes the
vector gives the claimed invariance. `exists_smallLevel_fixedVector` applies this result to a
nonzero vector of a smooth representation.

This is an internal consequence of the finite adelic compact-open basis and sufficiently
small level construction. It uses the same inverse-opposite identification as the
right-frame Clozel transfer matching.
