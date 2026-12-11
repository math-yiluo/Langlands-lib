# Standard intertwiner image in matrix size zero

For the cover of the trivial group \(\mathrm{GL}_0(F)\), the coefficient
inclusion is surjective. A genuine principal series vector is therefore
determined by the value of its scalar function at the identity. The coefficient
character itself gives such a scalar function with value \(1\), using the
trivial lifted radical, the trivial half modulus and the open identity subgroup.

The standard integral in this size is injective by
`HasKPIntertwiningIntegral.eq_zero_of_rank_eq_zero`. Its image is consequently
nonzero, and evaluation at the identity embeds that image into \(\mathbb C\).
The embedding is surjective by scaling a vector with nonzero evaluation.
`kpZeroSizeImageIsLine` gives the resulting linear equivalence.

This is the zero-size case of the local image calculation used with the
positive-size image theorem of Kazhdan and Patterson, *Metaplectic forms*,
Theorem I.2.9(a).
