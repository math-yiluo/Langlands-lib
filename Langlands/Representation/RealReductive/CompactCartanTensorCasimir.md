# The trace Casimir on a tensor product

For a real basis \(Y_i\) orthonormal for `R.lieTraceForm` and adapted to the Cartan decomposition, let \(\varepsilon_i\) be \(+1\) on the noncompact directions and \(-1\) on the compact directions. The real trace form underlying `R.complexTraceForm` then has complex dual basis \(2\varepsilon_i Y_i\). The factor of two comes from the symmetrization in `R.lieTraceForm`. Thus `traceCasimir_eq_two_smul_casimir_of_adapted` identifies `R.traceCasimir` with \(2\sum_i\varepsilon_i Y_i^2\).

The tensor derivative is the sum of the two commuting factor derivatives. Expanding its square on pure tensors yields the two factor Casimirs and twice `casimirMixedTensorAction`, the signed sum of the products of one derivative on each factor. `traceCasimir_sub_compact_sum_eq` restricts the normalized sum to the noncompact basis directions by subtracting the compact summands.

These are the signed-sum and tensor-expansion identities used in the calculation preceding (12.62) in Knapp, *Representation Theory of Semisimple Groups* (1986), p. 464, with the normalization of the Library’s trace form.
