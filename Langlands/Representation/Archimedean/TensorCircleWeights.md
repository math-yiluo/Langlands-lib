# Tensor products and circle weights

Let \(b_i\) be a finite basis of circle-weight vectors for the first
factor, with weights \(w_i\). Write a tensor uniquely as
\(\sum_i b_i\otimes y_i\). Its \(i\)-th coordinate after acting by \(z\)
is \(z^{w_i}\) times the circle action on \(y_i\). Since \(z^{w_i}\)
is invertible, the tensor has weight \(m\) precisely when \(y_i\)
has weight \(m-w_i\) for each \(i\).
`tensorCircleWeightSpaceEquivPi` gives the corresponding linear
equivalence with the product of those weight spaces.

Suppose \(w_i\le m\) for all \(i\) and the second factor has zero
weight spaces above \(l\). Above weight \(m+l\) every coordinate
vanishes. At weight \(m+l\), the nonzero coordinates can occur only
where \(w_i=m\), in which case the corresponding coordinate space
is the weight \(l\) space. For a finite-dimensional second factor,
`finrank_tensor_circleWeightSpace_top` gives the product of the
dimensions of the two extremal weight spaces.

This is the weight addition used for the exterior power tensored
with a finite-dimensional representation in Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed., II.5.3, printed p. 41, expressed along
a circle and with the first factor written in a weight basis.
