# Bounded projections for a finite internal sum

For a finite family of closed subspaces with internal sum equal to the
ambient Banach space, `internalSumEquiv` identifies the ambient space
with the product of those subspaces. Addition of the coordinates is
continuous and bijective, and the bounded inverse theorem makes its
inverse continuous. `internalSumProjection` is a coordinate of this
inverse. The included coordinates sum to the identity.

If a subgroup preserves every summand, its action commutes with each
coordinate projection followed by inclusion. When the subgroup has
finite index, the sum of the conjugates of each such operator over
cosets lies in the full group commutant. If the commutant is scalar
and the representation space is nonzero,
`exists_nonzero_smul_of_internalSum` shows that at least one of these
sums is a nonzero scalar. The sum over all coordinates is the subgroup
index times the identity.
