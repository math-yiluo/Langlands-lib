# Fields of definition over the regular locus

`RegularFlagBoundStatement` concerns a split pinned affine group over a
finite field $k$ in good characteristic, with algebraic closure $K$. Use
the adjoint action, a characteristic map and a Kostant section. Fix an
integral parameter $a$ over $K$ which is regular semisimple on the
punctured disc, with finite cameral algebra. Let $\Omega/K$ be an
algebraically closed extension, $x$ a point of the regular affine
Springer locus and $g$ a loop defining a fixed affine flag above $x$.

There is an algebraically closed intermediate field $K\subset E\subset
\Omega$ of transcendence degree at most $\delta(a)$, together with an
affine Springer point $y$ and a loop $h$ defining a fixed flag above it
over $E$. After extension, $h^{-1}g$ is integral and reduces into the
positive Borel. This is `SameFlag`, which also identifies the underlying
lattices after extension.

This is the regular part of the field bound used for Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 3.7.1, pp. 46–47.
The regular Springer dimension of Proposition 3.7.5 bounds the
transcendence degree needed to define the lattice. Over an algebraically
closed field of definition a classical fixed flag above its regular
residue element descends by `ClassicalFlagDescentStatement`. A constant
integral lift recovers an affine flag. The assertion only concerns flags
above the regular locus.
