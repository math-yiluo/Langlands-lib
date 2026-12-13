# Cartan entries and the minor weight

`kpCartanEntries` gives the diagonal of the projected positive lattice. Each exponent is the corresponding coordinate of the sum of fundamental cocharacters weighted by the nonnegative lattice parameters and multiplied by the covering degree. This formula comes from `projection_kpCartanLattice`. The exponents are decreasing in the weak sense, so the normalized absolute values are weakly increasing.

The square of the reciprocal norm of `kpCartanNormalizer` is the modulus of the Borel on this diagonal. The proof uses `kpTorusModulus_eq`, identifies the two normalizations of the absolute value on units, and rewrites the product over positive roots as an iterated product over pairs of indices in increasing order. For each lattice generator every ratio is at most one and the pair crossing the jump has ratio strictly less than one. This proves `one_lt_kpCartanNormalizer_sq`, the numerical growth condition in `kpPositiveCartan_coefficient_bound`.

Multiplication by a scalar preserves the order of the absolute values and cancels in each ratio. Applying `BaseChange.prod_div_le_minorSphericalWeight_sq` and comparing nonnegative square roots gives `kpCartanNormalizer_inv_le_minorSphericalWeight`. The scalar may be arbitrary, so the bound applies when choosing representatives modulo the center.
