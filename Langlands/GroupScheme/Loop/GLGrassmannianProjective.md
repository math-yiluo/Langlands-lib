# Projective stages for framed general linear torsors

`Langlands.GroupScheme.Loop.GLGrassmannianProjectiveStatement` asserts
that, over any field $k$ and for any natural number $r$, the affine
Grassmannian of $\mathrm{GL}_r$ over $k[[t]]$ admits a projective
`IndSchemePresentation`. The functor takes a commutative $k$-algebra to
framed disc torsors up to isomorphism. The presentation uses a sequence of
projective schemes over $k$, with closed transition morphisms and injective
natural maps on test points whose images exhaust the functor.

This is the GL case of the projective presentation discussed by B. C. Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §3.1, printed p. 39. The precise formulation on all affine tests
is derived using the lattice description and the Library definition of an
ind-scheme presentation. The statement does not assert smoothness or
reducedness of the stages.
