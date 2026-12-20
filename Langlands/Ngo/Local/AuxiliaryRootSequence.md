# The auxiliary sequence on affine tests

`Langlands.Ngo.Local.AuxiliaryRootSequenceStatement` compares the cameral
root functors of §2.4 in the auxiliary construction of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.9, pp. 51–52. Work over a field
in good characteristic and use the explicit auxiliary datum with
character lattice \(X_1=Q\oplus X\), where \(Q\) is the root lattice.
The coordinate map of the bases is specified by restriction of invariant
polynomials along \((q,x)\mapsto q+x\) on characters.

Write \(J\) for the original root functor, \(J_1\) for the pullback of
the auxiliary one and \(D(M)\) for the diagonalizable group of \(M\).
The statement gives natural homomorphisms
\[
  J \xrightarrow{i} J_1 \xrightarrow{p} D(Q),
  \qquad s:D(X)\longrightarrow J_1 .
\]
On every affine test \(i\) is injective with image the kernel of \(p\).
Under the isomorphism of the two cover rings induced by polynomial
restriction, \(i\) precomposes a character evaluation with restriction,
and evaluating at the invariant character \((q,-q)\) gives the pullback
of the value of \(p\) at \(q\). The composite \(p\circ s\) is restriction
from \(X\) to \(Q\). This factorization gives lifts for points of \(D(Q)\)
whose characters extend to \(X\). The statement makes no assertion of
surjectivity on arbitrary test rings.
