# Diagonal infinitesimal weights of the actual Harris coefficient

`HarrisCoefficientDiagonalWeightStatement` computes the action of
`coefficientLie` on a weight vector for the split coefficient
representation in the extended basis. For a diagonal tangent, the
eigenvalue is the sum of its diagonal coordinates times the corresponding
integral weight coordinates. This sum includes the multiplier
differential in the coordinate indexed by `none`.

The proof identifies the tangent point of the actual complexified real
Lie algebra with the image of the split torus point whose coordinates
are \(1+\epsilon v_i\). The tower map carries the tangent point over the
rational ground field to the tangent point for the coefficient field.
On the affine test over the complex dual numbers, the weight character
acts by \(1+\epsilon\sum_i \lambda_i v_i\). The basis comparison
identifies that action with the coefficient action. Taking the
epsilon coefficient gives the Lie eigenvalue.
