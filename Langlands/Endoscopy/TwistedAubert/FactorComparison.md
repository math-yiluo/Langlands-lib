# Comparing twisted factors by linear relations

This is an algebraic criterion for the comparison of twisted factors in the
fixed-cell calculation of AGIKMS §4.3, pp. 84–86. It applies to two stable
filtrations of representations of the same group. The orders on their
successive quotients can differ.

For one index on each side, a `StableSeries.GradeRelation` is a linear
subspace of the product of the two representations. Its projections have
images equal to the upper steps. A related pair has its first entry in the
lower step exactly when its second entry belongs to the other lower step.
The subspace is stable under the simultaneous group action and the pair of
operators.

Projecting the relation onto the two graded quotients thus gives two
surjective linear maps with the same kernel. The second descends through
the first to a bijective linear map. Applying the group action or the pair
of operators to representatives proves the intertwining identities for
this map. `common_of_relations` assembles these equivalences along a
bijection of indices to prove `CommonFactors`.
