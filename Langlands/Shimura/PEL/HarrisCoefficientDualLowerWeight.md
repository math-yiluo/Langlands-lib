# The lower weight of the actual dual Harris coefficient

`HarrisCoefficientDualLowerWeightStatement` starts with a highest
weight of the split coefficient representation for a base with
consecutive simple roots in each matrix block. It gives a nonzero
functional on the actual coefficient module whose dual Lie weight
in every block is the negative of that highest weight. The strictly
lower matrix units in each block kill the functional.

The proof takes a coordinate functional in a basis assembled from
the torus weight spaces. It chooses the coordinate in the
one-dimensional highest-weight space. The diagonal Lie action
acts on the basis by the integral torus weights. The diagonal
with entries \(-j\) in each block, indexed starting at zero, gives
an integer grading on the weights. Every simple root has degree
one, so no weight of the coefficient has degree above the highest
weight. A matrix unit \(E_{pq}\) with \(q<p\) lowers that grading
by \(p-q\). Its image has zero highest-weight coordinate, which
gives the claimed vanishing on the dual.
