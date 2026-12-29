# Reduction of weighted matrices with deeper eigenvalues

`GradedEntry` records a lift of a geometric matrix entry to a tame filtration
piece with its given reduction. In `GradedMatrix` the piece at entry \((i,j)\)
has depth \(d-v_i+v_j\). These shifts cancel at the intermediate index
in a product, so matrix multiplication adds depths by `LiftGrade.reduce_mul`.

`GradedMatrix.isNilpotent` applies this observation to a geometric matrix
\(M\) conjugate to a diagonal with entries \(x_i\) of valuation strictly greater
than \(d\). Write \(N\) for its weighted reduction. Each \(M-x_i I\) still
reduces to \(N\) at depth \(d\). The proof inducts on finite sets of indices,
forming the product of these factors in the same diagonalizing basis. Each
step sets another diagonal entry to zero, increases the total depth by \(d\)
and multiplies the reduction by \(N\). The product over all indices vanishes,
so the corresponding power of \(N\) vanishes too. This argument uses reduction
on all rational filtration pieces, including pieces with zero graded quotient.
