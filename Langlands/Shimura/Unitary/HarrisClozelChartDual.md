# Duality on the linear chart

The automorphism `linearDual` acts on each matrix factor by inverse transpose followed by reversal of both indices. It preserves the integral level. The reversal keeps the upper unipotent subgroup stable, so the induced involution on cosets has a particularly simple action on Iwasawa exponents. For the exponents in `LinearIwasawaExponents`, the tuple at each place becomes its negative in reverse order.

## Origin and proof

This is the matrix symmetry used to study inversion in spherical base change. The construction uses `Matrix.reindexAlgEquiv` for transposition across the opposite diagonal. This transposition reverses products, and composing with inversion gives an involutive homomorphism. The two integrality conditions on a unit and its inverse are exchanged up to permutation of entries.

The diagonal calculation identifies a diagonal power with `cocharMatrixUnit` and reads off its inverse. For an upper unipotent matrix, `IsUpper.inv` gives upper triangularity of the inverse, and multiplicativity of the diagonal part gives diagonal entries one. Applying both calculations to a representative in the defining Iwasawa decomposition proves `linearDual_exponent`.

For any group and level, `dualCosets` descends a level-preserving involutive homomorphism to a permutation of cosets represented by $gJ$. If two rational Hecke functions correspond under that permutation and the coset label transforms by a map $s$, `mapDomain_dual` identifies their sums grouped by label via pushforward by $s$. This is a finite reindexing identity for the underlying finitely supported functions.
