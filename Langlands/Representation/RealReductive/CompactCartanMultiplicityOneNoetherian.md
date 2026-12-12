# Compact highest-weight multiplicity one under the ascending chain condition

`GKModule.stableSpan` intersects all jointly stable subspaces containing a given
set of vectors. The intersection is stable under both the compact group and the
Lie algebra, and inclusion of the generating set characterizes its upper bounds.

`GKModule.isIrreducible_of_compactHighestWeight_finrank_one_of_wellFoundedGT`
uses this span to strengthen the multiplicity argument of
`CompactCartanMultiplicityOne`. Start with a nonzero compact highest-weight
vector and choose a maximal proper stable subspace of its stable span. The
vector survives in the quotient and remains a highest-weight vector there.
Exactness of the highest-weight spaces makes the quotient's highest-weight
space finite dimensional, so its multiplicity is positive. Since every cover
subquotient is equivalent to the same module, this positive multiplicity is
added at every cover.

A proper nonzero stable subspace has a cover ending at it by the ascending
chain condition. The same condition gives a cover ending at the full space
whose lower endpoint contains the proposed subspace. Monotonicity of
highest-weight dimensions and the two positive increases contradict total
multiplicity one.
