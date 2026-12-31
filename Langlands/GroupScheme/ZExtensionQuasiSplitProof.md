# Geometric Borels in central fppf extensions

`zExtensionQuasiSplit` applies the lifting direction of
`isQuasiSplit_iff_of_centralFppfQuotient`. The latter uses connected
reductivity of the source and target, fppf exactness and centrality of
the kernel. It works over any field.

For the lifting direction take the scheme-theoretic preimage of a
field-defined geometric Borel of the quotient. Its inclusion is closed,
and after base change to the algebraic closure its range is the inverse
image of the base-changed Borel functor. `baseChange_range` keeps the
presentation of the kernel, so `central_kernel_of_range` gives centrality
of the full kernel after base change. Hence
`AdjointParabolicPreimage.isBorelSubgroup_of_range_eq_comap` shows that
the preimage is Borel there. Geometric Borel descent supplies the
field-level Borel condition.

In the other direction `HomImage.exists_image` factors the composite of a
geometric Borel inclusion with the quotient map as a surjection followed
by a smooth subgroup's closed inclusion. The Borel clause of
`quotientParabolicImage` applies to this factorization.
