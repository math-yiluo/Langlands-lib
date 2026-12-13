# The Weyl factor in an ordered Levi chamber

`kpBlockDiscriminantFactor` multiplies the square roots of the absolute Weyl discriminants in the individual blocks, considered as a complex scalar. By `weylDiscriminant_scalar_mul` each factor is invariant under scaling that block.

For a covered Levi element projecting to the embedding of a tuple `y`, `kpParabolicTriple_modulus` identifies the covered modulus with the linear Levi modulus of `y`. As in `CoverInduced.half_modulus`, the continuous radical equivalence from the canonical splitting satisfies the projection identity required by `CoverInduced.radical_modulus`.

Assume a Levi diagonalization over a field with compatible valuation, with multiplicative valuations strictly increasing across blocks. Then `norm_kpBlockDiscriminantFactor_mul_inverseHalfModulus` gives the ambient Weyl factor times the norm of an arbitrary complex value as the norm of that value multiplied by the block product and the covered inverse half modulus. Apply `weylDiscriminant_eq_block_prod_inv_modulus` and the multiplicative square root on nonnegative reals, as in `KPContractingBlockGeometry`. The half modulus cancels against the inverse half modulus after pullback. This calculation uses the ordered diagonalization at the given element and requires no limiting argument.
