# Right translation in cell coordinates

Suppose $U,A,C$ are closed unimodular subgroups of a second countable locally
compact nonarchimedean group and $e(a,c)=ac^{-1}$ gives a homeomorphism
$A\times C\to U$. The coordinate `cellAction e u c` is the unique $c'$ such
that $cu=ac'$ for some $a\in A$. This is the action needed to change variables
in the intertwining integral for a general Weyl representative. The model is
`MatrixModel.exists_cellDecomposition`, with $C$ the intertwining radical.

The proof uses the product Haar argument of `PrincipalSeriesRadicalHaar`.
Pulling Haar measure on $U$ back by $e$ gives a left invariant measure on
$A\times C$, since left multiplication in the product acts by left and right
multiplication on $U$. By uniqueness of Haar measure, product Haar measure is
a scalar multiple of this pullback. Hence it too is invariant under the map
$F(p)=e^{-1}(e(p)u)$.

Write $F(1,c)=(b(c),r(c))$. Then $F(a,c)=(ab(c),r(c))$. Compare the volume of
$D\times S$ with that of its preimage, where $D$ is the level in $A$ of volume
one and $S$ is any measurable set in $C$. The slice over $c$ of the preimage
has volume one when $r(c)\in S$ and zero otherwise by right invariance on $A$.
Fubini gives invariance under $r$. Conjugate by inversion on $C$, which also
preserves Haar measure, to obtain `measurePreserving_cellAction`.
