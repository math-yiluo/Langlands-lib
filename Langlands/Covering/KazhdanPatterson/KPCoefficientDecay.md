# Rapid decay on the determinant norm kernel

`hasRapidlyDecreasingCoefficientsOn_kp` proves rapid decay for square-integrable coefficients modulo the center on the finite cover. The subgroup is the inverse image of the determinant norm kernel. The weight and height are the pullbacks of `BaseChange.minorSphericalWeight` and `BaseChange.matrixHeight`.

## Normalized rates

For a multiplicative character $w$ on the positive lattice and a product bound with rates $a_i$, `normalizedCartanRate` is $a_i |w(e_i)|$ on the coordinate generator $e_i$. This normalization arises by multiplying the coefficient bound by the inverse half modulus. If all the rates are positive and their normalized squares are strictly below one, the normalized rates admit a common upper bound $0<q<1$. Expressing a lattice point as a sum of multiples of the generators and multiplying the inequalities gives

$$\prod_i a_i^{d_i}\leq |w(d)|^{-1}q^{\sum_i d_i}.$$

## Passage from the lattice to the group

Apply `kpPositiveCartan_coefficient_bound` with `one_lt_kpCartanNormalizer_sq` and extend the bound by `compactTranslateLatticeBound` to the compact and finite translates supplied by `exists_kpCartanLattice_cover`. The norm of the coefficient is unchanged by the remaining central factor because its central character is unitary.

The central factor projects to a scalar. Move it next to the lattice point and use `kpCartanNormalizer_inv_le_minorSphericalWeight` to bound the reciprocal normalizer by the minor weight. The minor weight has uniform translation bounds and is bi-invariant under the open preimage of the integral group. Thus `exists_le_mul_of_compact_translates` bounds this weight by a constant times the weight at the original group element.

The determinant norm condition allows `exists_matrixHeight_cartan_bound` to bound one plus the height by a constant times $1+\sum_i d_i$. Now `isRapidlyDecreasingOn_of_geometric` gives the asserted decay. In characteristic zero, for genuine representations and the specified exponent condition on the kernel, `hasBoundedContinuousOrbitalAverage_of_kpCoefficient` then gives continuity at regular elliptic points and local bounds on the orbital integrals of the absolute value.
