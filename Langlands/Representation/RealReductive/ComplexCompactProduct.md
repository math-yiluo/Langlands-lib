# The two compact factors of a complex Lie algebra

Let \(J\) be a `CompatibleComplexStructure` on the real Lie algebra. On its
complexification, set \(S=iJ_{\mathbb C}\), the endomorphism `swap`. It is
an involution. The bracket identity for \(J\) gives
\([SX,Y]=S[X,Y]=[X,SY]\) by tensor induction. The dagger identity implies
that \(S\) anticommutes with the complex-linear Cartan involution \(\theta\).
It also anticommutes with real-form conjugation, since conjugation takes
\(i\) to \(-i\).

Write \(Q\) for the fixed Lie algebra of \(\theta\), identified with the
complexified compact algebra by `mem_kAlgebra_iff_complexLieCartan`.
`productEquiv` is the inverse of the Lie homomorphism
\[
 Q\times Q\longrightarrow L,\qquad
 (x,y)\longmapsto \tfrac12(x+y+S(x-y)).
\]
Expansion of the bracket proves the homomorphism property. If this image
is zero, applying \(\theta\) separates the two summands \(x+y\) and
\(S(x-y)\), so both vanish. For surjectivity, \(X+\theta X\) and
\(S(X-\theta X)\) belong to \(Q\). Half the sum of the diagonal pair for
the first vector and the antidiagonal pair for the second maps to \(X\).
Consequently the compact inclusion becomes the diagonal, and its composition
with \(S\) becomes the antidiagonal.
