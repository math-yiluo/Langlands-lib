# Adjoint action and centralizer of a diagonal with distinct entries

Let \(a_i\) be pairwise distinct elements of a field \(F\)
indexed by a finite type, and let \(D=\operatorname{diag}(a_i)\).
The field and the index type have independent universes.
`DiagonalAdjointStatement` states, and `diagonalAdjoint` proves, that the multiplicity of zero
in the commutator characteristic polynomial on the full matrix
algebra equals the number of indices, that the commutator image
complements the centralizer of \(D\), and that the centralizer
consists of polynomials in \(D\).

The commutator multiplies the \((i,j)\) entry by \(a_i-a_j\).
Thus the diagonal matrices form the maximal generalized zero
eigenspace, and its dimension is the zero multiplicity. The
commutator vanishes on each diagonal matrix and has image the
matrices of zero diagonal, because each off-diagonal entry can
be divided by \(a_i-a_j\). This gives the complementary
subspaces. A polynomial evaluated at \(D\) applies to each
diagonal entry separately, so Lagrange interpolation gives
every diagonal matrix as a polynomial in \(D\).

These computations use the adjoint characteristic polynomial
in the regular set convention of Harish-Chandra's *Admissible
invariant distributions on reductive \(p\)-adic groups*,
Introduction, printed p. 2. They provide the distinct-eigenvalue
case of the Cartan geometry used in §1.
