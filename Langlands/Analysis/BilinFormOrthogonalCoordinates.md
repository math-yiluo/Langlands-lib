# The quadratic operator in orthogonal product coordinates

Suppose a linear coordinate equivalence \(e:V\times W\to E\) identifies
a nondegenerate form on \(E\) with the orthogonal sum of forms on \(V,W\).
`bilinFormProductLaplacian` adds the two Hessian contractions of a function
on \(V\times W\) along the sections through the evaluation point.
`bilinFormLaplacian_eq_orthogonalCoordinates` identifies that sum with
the ambient Hessian contraction under \(e\).

The proof uses the image under \(e\) of the product basis. The image
of the product of the two dual bases is its ambient dual basis by the
block diagonal pairing. Each Hessian term in the basis sum is the
corresponding term on a coordinate section by the chain rule for an
affine inclusion. `nondegenerate_first_of_orthogonalCoordinates`
derives nondegeneracy of the first factor by extending a radical
vector to the ambient space via \(v\mapsto e(v,0)\).
