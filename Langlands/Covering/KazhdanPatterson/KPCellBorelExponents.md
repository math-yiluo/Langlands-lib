# Linear regular-cell exponents and the normalized Borel Jacquet multiset

For an admissible representation of $\mathrm{GL}_{r+1}(F)$ over a $p$-adic field and a uniformizer of order one with valuation below one, `kpCellExponents_eq_borelJacquetMultiset` identifies the regular-cell exponents with `BaseChange.borelJacquetMultiset`. This comparison includes multiplicities and allows ramified representations.

The identification follows from the two fixed-space descriptions in the Library. The modulus is trivial on the integral diagonal, so `borelJacquetNormalization` and `borelJacquetFixedEquiv` give `kpCellBorelEquiv`. Under this equivalence `kpCellBorelEquiv_conj` carries the normalized lattice action multiplied by the Levi half-modulus to the unnormalized elementary Jacquet action. The proof uses the order of each diagonal entry to compute its normalized action and the Levi embedding to compare the two coinvariant models.

For each strictly decreasing weight, `kpCellLattice_trace` expresses the regular-cell character sum as a trace with the inverse diagonal half-modulus. Conjugation preserves trace and `kpDiagonalHalfModulus_eq_sqrt_leviModulus` identifies the scalar that cancels this factor. Then `borelJacquetWeightTrace` computes the resulting normalized trace and `kpCellCharacterSum_injective` recovers the multiset.
