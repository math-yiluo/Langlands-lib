# Cartan restriction and positivity of the inverse form

`CartanCasimir.ofInvariant` constructs the data of `CasimirParameter`
from a nondegenerate symmetric invariant form on a finite-dimensional
complex Lie algebra and a split Cartan \(H\).

The restriction is nondegenerate by the weight decomposition in
`IsSplitCartan`. If \(x\in H\) pairs to zero with \(H\), it pairs to
zero with the whole zero weight space. For a weight vector \(y\) of
nonzero weight \(\alpha\), choose \(h\in H\) with \(\alpha(h)\ne 0\).
Then
\[
  \alpha(h) B(x,y) = B(x,[h,y]) = B([x,h],y) = 0.
\]
Expanding in the weight basis now shows \(x=0\) by nondegeneracy
on the ambient algebra. This proves `nondegenerate_restrict`.

`CartanCasimir.gram` is the matrix \(M=(B(b_i,b_j))_{ij}\) of the
restriction to \(H\). `nonnegative_of_gram` derives the condition of
`CasimirRadius` from positive semidefiniteness of \(M\). For a
covector \(f\) real on the basis let \(x\) represent \(f\) via \(B\)
and let \(z\) be its coordinates. Symmetry gives \((Mz)_i=f(b_i)\).
Consequently \(z^*Mz=\overline{f(x)}\), so \(f(x)\) itself is real
and nonnegative. By definition this is the inverse quadratic value.
