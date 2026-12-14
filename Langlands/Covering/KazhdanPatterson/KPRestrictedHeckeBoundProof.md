# Combining the local Hecke algebras

`kpRestrictedHeckeBound` proves the [restricted product bound](KPRestrictedHeckeBoundStatement.md).
Let \(V\) be the space fixed by the full level \(K\), and let \(V_i\) be
the fixed space for the copy of \(K_i\) supported at coordinate \(i\).
Write \(e_i\) for coordinate inclusion, \(T\) for the global compressed
translations and \(T_i\) for the local ones. We have \(V\subseteq V_i\).

## Single-coordinate operators

For \(x\in V\), the vector \(T_i(g)x\) belongs to \(V\). Indeed, write
any element of \(K\) as \(e_i(k_i)z\) with \(z_i=1\) and \(z\in K\).
The first factor fixes all of \(V_i\). The second factor and its inverse
commute with the local action, so the restriction of the second factor
to \(V_i\) commutes with \(T_i(g)\) and fixes \(x\).

More generally suppose only that \(z_i=1\). For \(x,y\in V\), the vector
\(\pi(z^{-1})y\) belongs to \(V_i\). Thus
\[
 \langle y,T(z e_i(g))x\rangle
 =\langle \pi(z^{-1})y,T_i(g)x\rangle.
\]
Taking \(z=1\) identifies \(T(e_i(g))\) with the restriction of
\(T_i(g)\). Substituting this back gives
\(T(z e_i(g))=T(z)T(e_i(g))\), the lemma
`RestrictedHecke.heckeOp_mul_single`. It implies that the single-coordinate
operators at distinct places commute. Induction on the finite set of
coordinates outside the level shows that they generate all compressed
translations, since a level element has identity compression.

## A finite-dimensional space of products

The algebra generated on \(V\) at one place is finite dimensional.
Each of its elements intertwines the inclusion \(V\to V_i\) with some
operator in the given local algebra, by induction on algebra generation.
Composing with orthogonal projection back to \(V\) places these elements
in a linear image of that finite-dimensional algebra. Scalar operators
restrict to scalars as well.

Start with the span of the identity. For each of the finitely many
exceptional indices, replace the space by the span of products of the new
local algebra on the left with the preceding space. This preserves finite
generation. By commutation the resulting space remains stable under left
multiplication by the earlier generators. It contains the identity and
is stable under all the single-coordinate generators, including the
remaining scalar ones. Their stabilizer algebra therefore contains every
compressed translation and, by unitarity and `heckeAlgebra_le`, the whole
Hecke algebra. Applying its elements to the identity puts the algebra
inside the finite-dimensional space of products.
