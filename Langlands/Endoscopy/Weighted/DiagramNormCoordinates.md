# Recovering the shifted toral point from the quotient

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151, passes from the connected fixed torus to the quotient in the sequence of isogenies defining \(j_*\). The inverse on Lie algebras enters the argument of the exponential in §5.4, p. 152. The calculation here identifies the stable class of a lift through the differential of the torus map.

Fix a field extension \(K/F\), Lie diagram, inner identification and [shift data](DiagramLeviShift.md) `D`. Let \(q:T\to S\) be a morphism between commutative group schemes with character coordinates `r` and `s` over \(K\) from the lower Levi and the source, respectively. `NormCoordinates` compares the two pairings
\[
 \langle r^{-1}(q^*s(\chi)),D.\mathrm{inner}(y)\rangle
   =\langle\chi,\pi(g(y))\rangle .
\]
Here \(y\) ranges over barred ambient cocharacters, \(\chi\) over source characters, and \(g,\pi\) are the ambient lattice map and the quotient of the diagram. Given [realizations](DiagramTorusRealization.md) of both sets of coordinates, `norm_iff` equates this condition with equality of the two maps on cocharacters. This uses contravariance on characters and perfection of the source pairing.

`norm_toral` extends the identity to tensors over \(K\) by linearity. Suppose \(K\) has characteristic zero and the two group schemes are affine. For a rational tangent vector \(Z\) of \(T\), assume the character differentials of \(dq(Z)\) are those of \(\pi g(Y)\) for some barred ambient cocharacter tensor \(Y\). Then `recover` identifies the character differentials of \(Z\) with the point given by transporting \(Y\) by `D.inner`. Indeed the differentials define an additive functional on the character lattice. Write it as a cocharacter tensor using the perfect pairing, and pull this tensor back by the inverse of `D.inner`. Naturality of the character differential and `norm_toral` give the same image under \(\pi g\) as \(Y\). The scalar extension of \(\pi g\) is injective by the diagram center calculation.

In `norm_mem` the ground field is nonarchimedean local. Use a normed splitting field \(N\) of the source torus in a tower \(F\subset N\subset K\), with \(N/F\) and \(K/F\) Galois and \(K\) of characteristic zero. Assume a [torus match](DiagramTorusMatch.md) in the descended root chart, a lower realization, `NormCoordinates` for the geometric chart, and \(dq(Z)=X\) for the match vector. The geometric splitting of the diagram identifies the first coordinates with \(\pi g\) applied to the second coordinates. Now `recover` gives all character equalities for the lower realization. Its image of \(Z\) belongs to the stable toral class of the shifted point.
