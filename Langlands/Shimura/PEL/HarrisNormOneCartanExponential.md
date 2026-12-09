# The matrix exponential of a commuting tangent slice

The local conjugation coordinates of `BoundarylessConjugationSlice` use
ordered products of one-parameter subgroups. In the matrix realization
of the norm-one group, `HarrisNormOneCommutingSliceExponentialStatement`
identifies that product with the matrix exponential of the sum whenever
the parameter subspace consists of pairwise commuting matrices.

The proof first applies `exists_exp_of_continuous_add_mul` to the matrix
image of a one-parameter subgroup. The subgroup is an integral curve of a
left-invariant field. The derivative of the matrix realization at the
identity is the tangent inclusion, so uniqueness of the derivative
identifies the generator of the matrix exponential. The basis coordinates
sum to the parameter, and the exponential addition law for commuting
matrices then identifies the ordered product. Injectivity of the matrix
realization gives `harrisNormOneCommutingSlice_add`, the additive group
law for the parameter map.
