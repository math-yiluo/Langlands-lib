# Monomial matrices and the similitude Iwahori

The monomial matrices considered here have one entry in each column and row, with the nonzero entries given by integer powers of a common scalar unit. Inverse adjoint reverses the coordinate indices and changes the signs of the exponents. The families of permutations and exponents that respect these identities give a subgroup of the multiplier-one similitudes.

At a scalar uniformizer, conjugation permutes the entries of a matrix and shifts their valuation by the difference of the corresponding exponents. The usual Iwahori bounds require order at least one below the diagonal and order at least zero elsewhere. `monomial_conj_mem_iwahori_iff` expresses both conditions by entry bounds on the original matrix. Conjugation keeps the determinant a unit, so the resulting integral matrix has integral inverse. This is the matrix calculation used to compare the root subgroups in the multiplication of Iwahori double cosets in Casselman (1980), §1.
