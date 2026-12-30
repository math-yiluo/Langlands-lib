# Comparing normalizer actions over two fields

This module develops the operations on leading terms and geometric actions needed to compose the factors in `Chart.PairedTransporters`. All comparisons take place in the common lattice and the common algebraic closure of the residue field.

## Leading terms

`Rechart.Term P x s u` means that the geometric scalar $x$ comes from the degree $s$ piece of the tame field and reduces there to the unit $u$. `Matches` requires a common pair $(s,u)$ for two scalars. `exists_graded_pair` with sign $1$ turns `SameGradedTerm` into such a pair when the first scalar is nonzero. Equal integral signs match in degree zero.

Multiplication adds degrees and multiplies residues by `LiftGrade.reduce_mul`. A nonzero reduction forces the valuation to equal the indicated degree by the kernel formula for reduction. Thus the inverse belongs to the piece of opposite degree. Reducing the product with the original scalar in degree zero gives the inverse residue. These rules also give matching integral powers.

## Geometric actions

`Acts C n w` records conjugation by $n$ on the chart torus and the adjoint action on its tangent. If $h$ is sent to $h'$, the convention is $(w\chi)(h')=\chi(h)$ in chart coordinates. The tangent action is precomposition by $w^{-1}$. `Paired` adds the same data for the other field and requires matching multipliers on corresponding root lines. The map on roots induced by $w$ is injective and the root set is finite, so it is a permutation.

For a product one follows each line through the right factor and then the left, multiplying its two scalars. For inversion, the permutation gives the source line and the reciprocal gives the multiplier. On the torus, evaluation of the transformed characters prescribes a point by splitness. Conjugating this point forward and testing all characters gives the original point, proving the inverse formula.

`Paired.restrict` descends the action of a reflection in a surviving root. The smaller root set is stable because `LeviCoordinates.reflection` identifies the reflection with one in the smaller root datum. `Chart.Restricts` provides the torus comparison in both directions and preserves the toral and surviving root vectors. Injectivity on points and on tangent vectors then gives the formulas in the smaller group.

Finally, a torus point acts trivially on the torus and its tangent, and by character values on the root lines. For a coroot evaluated at a unit each value is an integral power of the unit. The pairing clause of `LeviCoordinates` identifies the exponents, so matching units give paired coroot actions.
