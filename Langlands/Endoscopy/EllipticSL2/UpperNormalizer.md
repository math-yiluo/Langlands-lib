# Inversion by the simple representative in rank one

For a pinning over an extension \(K/F\) of characteristic zero on the
geometric side, `UpperRootCoordinates` specifies three matrix formulas.
In a representation \(M\) of the \(K\)-points in \(\mathrm{SL}_2(K)\), the
simple coroot has value \(\operatorname{diag}(v,v^{-1})\) at every unit
\(v\). The normalized upper root map \(x\) and an opposite-weight map
\(y\) have values
\[
 x(1)=\begin{pmatrix}1&t\\0&1\end{pmatrix},\qquad
 y(-1)=\begin{pmatrix}1&0\\-t^{-1}&1\end{pmatrix}
\]
in these coordinates, with \(t\) the image of a unit of \(F\).

`UpperRootCoordinates.hasUpperRootMaps` proves the scheme normalizer
condition in `HasUpperRootMaps` when \(M\) is injective. This derives the
condition for the three-term representative of Langlands–Shelstad,
*On the definition of transfer factors*, §2.1, from the matrix conventions
of `EllipticSL2.Splitting`. Existence of the two root maps is an input.

Every element of the pinned torus commutes with the simple coroot at
\(2\). In `diagonal_of_commute_two` the two off-diagonal entries therefore
vanish, since \(2\ne 2^{-1}\), and determinant one gives the other entry
from the first. By `tits_val`, the matrix of \(x(1)y(-1)x(1)\) is
\(\left(\begin{smallmatrix}0&t\\-t^{-1}&0\end{smallmatrix}\right)\).
Direct multiplication in `tits_inverts_diagonal` shows that conjugation
by this matrix inverts all diagonal points. `normalizer_of_tits` uses
injectivity to recover this identity on points of the group, and
`IsSplitTorus.hom_ext_kpoints` to identify the two maps from the split
torus to the affine group scheme. The resulting torus automorphism is
\(-\mathrm{id}\) in additive notation for homomorphisms.
