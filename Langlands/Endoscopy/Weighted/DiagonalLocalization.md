# A principal open under Galois descent

Let \(K/k\) be a finite Galois extension and \(A\) a commutative
\(K\)-algebra with a semilinear action of \(G=\operatorname{Gal}(K/k)\).
For \(t\in A^G\), `awayFixedMap_localization` identifies the canonical
map
\[
 A^G\longrightarrow (A[1/t])^G
\]
as localization at \(t\). This supplies the principal opens used to
compare the two affine charts of a diagonal pencil.

The universal property of localization extends each automorphism, since
the image of \(t\) is a unit, and gives the action laws by uniqueness.
The resulting action is `awayDescent`. Its trace commutes with restriction
by additivity and equivariance. The inverse of \(t\) is fixed by uniqueness,
and equality after localization can still be cleared by a power of \(t\)
in the fixed ring.

It remains to express an invariant fraction \(y\) using an invariant
numerator. Choose \(m\) and \(a\in A\) with \(yt^m\) the image of \(a\).
By separability take \(c\in K\) of field trace one. The group trace of
\(ca\) in \(A\) is fixed. Its image in the localization is
\(\operatorname{Tr}_{K/k}(c)yt^m=yt^m\), by the trace formula for
semilinear actions on scalar multiples of fixed elements. This proves
the fraction condition even when the group order vanishes in \(k\).
