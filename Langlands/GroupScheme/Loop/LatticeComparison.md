# Lattices and framed disc torsors

`Langlands.GroupScheme.Loop.LatticeComparisonStatement` asks for a natural
bijection between lattices in $A((t))^r$ and framed $\mathrm{GL}_r$-torsors
on $\operatorname{Spec} A[[t]]$ up to isomorphism. A frame here is a section
on $\operatorname{Spec} A((t))$. For a coefficient map $A\to B$, the
lattice corresponding to the pulled-back torsor must equal the
$B[[t]]$-span of the coefficient images of the old lattice. The statement
uses the inverse bijection to express this equality of submodules.

The base is any commutative ring, and all commutative algebras over it
are test objects. Lattices are the finite projective disc submodules
spanning the Laurent columns, as in `Langlands.GroupScheme.Loop.Lattice`.
There is no choice of basis over the disc.

This is a derived functorial form of the GL lattice description in
B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §3.1, printed p. 39. The field-point description
there motivates the comparison. Its extension to arbitrary test rings uses
projective modules and extension by the disc span.
