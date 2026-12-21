# The Weyl form in block coordinates

AGIKMS §6.4, pp. 111–112, uses determinant twists on Levi blocks. A twist by an exponent \(b\) on a block of size \(m\) has exponent \(mb\) on a scalar matrix. This module explains how the block size also enters the comparison with a form on the real character space. The argument is a linear algebra calculation for the form induced from the relative Weyl group.

In `ambient_diagonal` the basis vectors lie in one orbit, so invariance gives all of them the same positive squared length \(c\). For each pair of distinct vectors a Weyl element negates the first and fixes the second. Their product under the form is therefore zero.

Write \(R\) for restriction from the maximal split torus to the split component, \(L\) for the orthogonal lift, \(B'\) for the ambient form and \(B\) for the induced form. Fix a restricted coordinate \(\omega\) and a block cocharacter \(y\). For an ambient basis \(e_j\), set \(d_j=\langle R e_j,y\rangle\). Suppose that \(R e_j=d_j\omega\) whenever \(d_j\ne 0\), and that \(\sum d_j^2=m\). Then \(z=\sum d_j e_j\) restricts to \(m\omega\). On basis vectors, hence on the ambient space, \(B'(v,z)=c\langle Rv,y\rangle\). Substituting \(v=L\xi\) and using compatibility gives

\[
  m B(\xi,\omega)=c\langle \xi,y\rangle .
\]

`block_dual` proves this formula, also allowing \(\omega=y=0\) without the size condition. `BlockBasis.dual` applies it with `weylInducedCharacterForm_compatible` for every coordinate with a common \(c\). The basis, Weyl actions and restriction identities are hypotheses. In particular the sign condition needs separate verification for each root datum.
