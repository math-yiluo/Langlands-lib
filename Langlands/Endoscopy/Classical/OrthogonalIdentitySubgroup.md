# Connected realizations inside the full orthogonal groups

Here the identity subgroup means the points of the algebraic identity
component, cut out by determinant one. The construction implements this
interpretation of the connected orthogonal cases of AGIKMS §§1.1–1.2 and
Appendix C.1. It concerns only representations on this subgroup.

For `SplitBC.OddOrthogonal` the form is the symmetric antidiagonal matrix.
`fullPoints` imposes its isometry condition, and `mem_special_iff` identifies
`special` with the determinant kernel there. The topological isomorphism
`specialEquiv` removes one level of subgroup membership, preserving every
matrix entry. Its inverse restores that membership. Both maps are continuous
by the subspace topology. `specialRealization` transports the odd orthogonal
realization of `SplitBCRationalComparison`, and `specialNormalizedComparison`
gives the resulting normalized comparison, including rank zero.

For `ClassicalTits.Even` the topological isomorphism is `specialEquiv` from
`TitsEvenFullTopology`. `specialRealization` and `specialNormalizedComparison`
apply to any connected realization in the matrix coordinates for either
discriminant. They use `RationalChangeGroup` and the normalized functor
comparison in `ClassicalNormalizedComparison`.

The membership and maximality lemmas for a change of group use inverse images
in both directions. In particular `specialParabolic_maximal_iff` tests the
intersection with the full orthogonal parabolic by the matrix stabilizer of
`stableFlag s`, which drops a completion following the last common cut.
`restrictedLevi` and `restrictedData` carry specified coordinates and rational
data for that stabilizer to the intersection. `restrictedLevi_parts` identifies
the Levi and radical there when the starting coordinates use the matrix Levi
and radical, by the three membership tests of `TitsEvenFullTopology`.
