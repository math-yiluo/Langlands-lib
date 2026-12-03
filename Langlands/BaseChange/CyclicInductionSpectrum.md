# The characteristic polynomial of restriction of scalars

`CyclicInductionSpectrumStatement` describes the characteristic polynomial
of a matrix on restriction of scalars from a cyclic field extension `E/F`.
Over `E`, it is the product of the characteristic polynomials of the
entrywise Galois conjugates. If the restriction is regular semisimple,
the conjugate polynomials are separable and their pairwise resultants
are nonzero. The setting allows independent field universes.

The matrix with rows `(τ_i(b_j))_j` is invertible. Distinct algebra
embeddings are linearly independent over `E`, and evaluation on the
basis is an isomorphism from `F`-linear maps `E → E` to coordinate rows.
This evaluation matrix intertwines multiplication by `x` over `F`,
read after scalar extension, with the diagonal matrix of the `τ_i(x)`.
Applying the same evaluation matrix in each block intertwines the
restricted matrix with the block diagonal of the conjugate matrices.
Determinant multiplicativity on the characteristic matrix gives the
characteristic polynomial of that block diagonal as the stated product.

For a regular restriction, the product stays separable on extension
of scalars, and any single factor or product of two distinct indexed
factors divides it. The single-factor divisibility gives separability,
and the two-factor divisibility gives coprimality. Each cross-resultant
is therefore nonzero. Taking their product proves nonvanishing of the
quantity in the second transfer factor.

This gives the eigenvalue comparison used for Waldspurger's transfer
factor and the discriminant ratio in *Sur les intégrales orbitales
tordues pour les groupes linéaires* (1991), II.4, pp. 857–858, and VIII.5,
p. 895. The resultant product is that of Henniart–Herb, *Automorphic
induction for GL(n)* (1995), §3.2, pp. 139–140.
