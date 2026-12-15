# Translation of the inducing character along a Cayley wall

`wallLeviExponential` is the exponential in the norm-one Levi of the wall coordinate transported back by `wallLeviCartanEquiv`. Its image in the ambient group is the exponential of the common tangent. The wall logarithm with integer coordinate $n$ gives the product of the $n$-th power of the central coroot sign and this exponential at $u+z$.

Regularity of the split point at positive coordinate one implies regularity of its Levi part by factorization of the absolute Weyl discriminant. Central translation preserves regularity, so the Levi exponential is regular for all sufficiently small $z$.

`normalizedZeroLeviCharacter_mul_of_mem_center` derives covariance for a central scalar action from local trace covariance on the full slice, using central invariance of the discriminant. When the sign acts by a scalar $a$ with $a^2=1$, both actions factor through parity. Hence `normalizedZeroLeviCharacter_wall` extracts the factor $a^n$ for every integer coordinate, including negative ones.

`inducedCharacter_eq_adjacent_of_fullCompact` combines this translation with `inducedCharacter_eq_adjacent_iff_fullCompact` and Harish-Chandra integrality. For a connected ambient group at split exponent zero, it proves equality of the induced character and the sum of the two adjacent limit characters near the wall for every positive ray coordinate. It assumes the prescribed residual scalar action and the full compact character formula on regular Levi exponentials.
