# Extension by zero of the integrated Levi kernel

`ParabolicPair.inducedLeviKernel_mul_right` gives the right covariance of the
Levi kernel under \(K\cap M\). For each fixed vector, the product-coordinate
formula in `InducedCompactPictureLeviAction` is an integral against left Haar
measure on the inducing slice. Right multiplication by an element of
\(K\cap M\) preserves this measure because the modular character is one there.
After this substitution, the two compact arguments cancel the inserted
group element in the test. The inducing representation contributes its
value at that element on the right.

Unitarity makes the adjoint rows covariant vectors. Taking the inner product
of a test vector with each row in \(L^2(K)\) shows that the kernel operator
vanishes on the orthogonal complement of the induced subspace. The
vectorwise orbit formula identifies the restriction to that subspace
on smooth induced vectors, hence on the entire subspace by density.
`ParabolicPair.exists_pos_map_and_inducedLeviKernelOperator_eq_extension`
combines these equalities with the scalar of the forward Haar formula.
