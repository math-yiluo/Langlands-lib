# Block conditions for diagonal parabolic pairs

This calculation relates `ClassicalForm.FlagPair` to the block language of
`SelfDualBlocks` for AGIKMS §§1.2 and 1.7. It works for integer labels
in any order, including multiple indices with the same label.

For two labelings \(l,l'\), `intertwine_iff` reads the matrix equation
\(D'X=XD\) entry by entry, where \(D_{ii}=-l(i)\) and \(D'_{ii}=-l'(i)\).
A nonzero entry requires \(l'(i)=l(j)\), and this condition suffices.
For the image of a group element it is equivalent to conjugating the two
regular elements. Thus `lift` and `lift_carries` apply the grading results
to such a representative, without assuming compactness.

With the same labels, the commutant is the block diagonal algebra.
Regularity identifies its intersection with the group Lie algebra as
`pair.leviLie`. The split part consists of the self-adjoint Lie elements
commuting with all such block diagonal Lie elements. Group Levi membership
implies block diagonality since it fixes the regular element. This argument
gives only this implication at group level.

For the radical the key result is `mem_contraction_iff`. A single entry
at \((i,j)\) is an eigenvector of the commutator with \(D\) of weight
\(l(j)-l(i)\). The positive weight entries contract by
`mem_contractionSpace_expUnit_of_sub_eq_smul`, hence so does their sum.
Conversely, multiplying by the two coordinate projections on the left and
right preserves contraction because they commute with \(\exp D\). This
isolates a single contracting entry. If its weight is zero it commutes
with \(\exp D\) and is orthogonal to itself for the involution trace form.
If the weight is negative its adjoint has positive weight, so both it and
its adjoint contract. Orthogonality of the contracting space and its adjoint
again gives zero self-pairing. Positivity forces the entry to vanish.

Intersecting with the Lie algebra gives `mem_nilradical_iff`. Applying the
contraction criterion to the matrix of \(g\) minus the identity gives
`mem_nilradicalSubgroup_iff`, precisely upper block triangularity with
identity diagonal blocks. For monotone labels this is membership in the
unipotent subgroup of `SelfDualBlocks.shape`.
