# Root hyperplane bounds in diagonal Borel parameters

`IsKPBorelCharacterRootHyperplaneBounded` is the local holomorphic bound
in the form of Bernstein–Lapid, *On the meromorphic continuation of
Eisenstein series*, Theorem 2.3 (6), expressed in the diagonal chart of the
standard Borel of \(\mathrm{GL}_r\) over a number field. It takes the
root forms from the standard parabolic presentation with a finite Weyl
group instance. The bound is formulated for a family of complex-valued
functions on an arbitrary evaluation set and a domain in the character
parameter space.

Each radical root is the restriction of the root of an ordered pair
\(i<j\). Choose such a pair for each root in the finite set supplied by
the bound. The chosen pairs are distinct because each pair determines
the corresponding root. The root form in the diagonal chart is the
difference of the two exponents times a positive constant. The product
of these constants, raised to the exponent of the bound, is nonzero.
Dividing the holomorphic extension by this constant gives
`IsKPRootHyperplaneBounded` on the inverse image of the domain.
