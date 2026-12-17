# Local loop representatives for framed torsors

`Langlands.GroupScheme.Loop.LocalRepresentativeStatement` concerns an
affine smooth group over \(k[[t]]\) and a framed disc torsor class with
coefficients in a commutative \(k\)-algebra \(A\). There is one faithfully
flat \(A\)-algebra \(B\) over which the class comes from an element of
\(G(B((t)))\) via `ofLoop`.

This is an auxiliary statement for the quotient description in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.1, p. 39.
The extension is in the coefficient algebra. The expected local
trivialization comes from taking a point of the special fibre over a
faithfully flat algebra, then using smoothness to lift that point over
the complete disc. `CosetImageStatement` expresses the relation between
such a trivialization and a loop representative. No global choice of
trivialization over \(A[[t]]\) is asserted.
