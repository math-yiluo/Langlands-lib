# The determinant criterion for local Hermitian congruence

The theorem `exists_congruence_of_det_ratio_norm` compares nonsingular
Hermitian matrices over a separable quadratic extension of a nonarchimedean
local field in characteristic different from two. If the determinant of
`H` is the determinant of `G` times the norm of an element of the quadratic
extension, it produces an invertible matrix `P` with \(P^*GP=H\).

The proof applies `exists_even_gram_congruence` to the two even-dimensional
matrices \(H\oplus(-G)\) and \(G\oplus(-G)\). Their signed determinants are
norms. The same antidiagonal Gram matrix therefore gives an isometry between
the two doubled spaces. Witt extension adjusts this isometry to fix the
common summand, and restriction to its orthogonal complement gives the
desired congruence.

The local classification by dimension and determinant class is used in
M. Kneser, *Lectures on Galois Cohomology of Classical Groups* (1969), §5.7,
printed p. 87 (PDF p. 93). Literature ID
`kneser-1969-galois-cohomology-classical-groups`, SHA-256
`55309defa8ea7b311d5d6959832029ee6a0245330b7d0e45b2524e62283809a0`.
