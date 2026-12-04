# Openness of a complex monic root projection

`isOpenMap_monicRootProjection` concerns a family \(p_b(T)\) of monic
complex polynomials of fixed degree \(d\), where \(p_b(t)\) depends
continuously on \(b\) for each \(t \in \mathbf C\). The root locus in
the product of the parameter space and \(\mathbf C\) has open
projection onto the parameter space.

The proof uses the factorization of \(p_b\) into its \(d\) linear
factors, with multiplicities. If \(\lvert p_b(t)\rvert<r^d\), at least
one root of \(p_b\) has distance less than \(r\) from \(t\), since the
norm of the value is the product of those distances. For a root
\((a,t)\) in an open subset of the locus, choose a product neighborhood
inside the corresponding ambient open, with a disk of radius \(r\)
around \(t\). The norm inequality holds on a neighborhood of \(a\)
and gives a root in the disk over every parameter there. This is the
product-of-root-distances argument that Mathlib uses for continuity of roots in
`Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt`.

`isOpenMap_monicPolynomialRootProjection` applies the result to
evaluation of multivariate polynomial coefficients. In this case
continuity follows by summing the specialized coefficient functions,
and monicity keeps the degree fixed under each specialization.
