# Determinants of blocks in a split lattice

`LatticeRetraction F L V` consists of linear maps \(i:V\to E\) and
\(p:E\to V\) with \(pi=1\) and \(ip(L)\subseteq L\). The submodule \(L\)
is over a commutative ring \(R\). The definition records the projection
needed to take a block of an operator preserving a lattice. For example,
the two spaces in a sign decomposition of a Lie algebra give the summand
and kernel in such a retraction if their projections preserve the lattice.

For the determinant results, \(R\) is a principal ideal domain, \(F\)
is its fraction field, the scalar actions are compatible and \(L\) is a
full lattice. For any endomorphism \(T\) preserving \(L\), the block \(pTi\)
preserves the projected lattice \(p(L)\). The latter is finitely generated
and spans by surjectivity of \(p\). Extending an \(R\)-basis of that
lattice to an \(F\)-basis of \(V\) identifies the matrix of the block with
the image of the integral matrix of its restriction. Taking determinants
gives `block_det`.

Suppose now \(V\) is finite dimensional, \(T=ABC\), \(A\) and \(C\) are
unipotent, \(A\) preserves the kernel of \(p\), \(Bi=ib\) and \(C\)
preserves the image of \(i\). Then
\[
 pTi=(pAi)b(pCi).
\]
The powers of \(A-1\) descend through \(p\), and those of \(C-1\)
restrict through \(i\). Thus both outside blocks are unipotent. Their
determinants equal one by evaluating the characteristic polynomial of
the nilpotent difference from the identity. Consequently \(\det b\)
belongs to the image of \(R\) in \(F\). This proves `factor_det`.
The version `det_of_split` constructs the retraction by projection along
a given complement, using the decomposition of each lattice element into
lattice elements in the two summands.
