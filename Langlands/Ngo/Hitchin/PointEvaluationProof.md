# Geometry of evaluation at a rational mark

`Langlands.Ngo.Hitchin.pointEvaluation_proof` proves
`PointEvaluationStatement`. Let $X$ be a smooth proper geometrically connected
curve over a field $k$, and let $D$ be a line bundle of degree greater than
$2g(X)$. Assume `HasSplitPresentation D C` and fix a scheme $A$ with an
isomorphism representing the functor of sections of $C$ over $X$. At any
$k$-rational mark $x$, evaluation of the resulting universal section defines
a smooth surjective map $A \to C_x$ with geometrically irreducible fibres.

The proof applies `SectionCoordinates.of_firstJet` to `firstJet`. The mark
is a closed immersion because it is a section of the separated structure
morphism. Its source has length one over $k$, so interpolation gives
surjectivity of restriction to $x$.

In each linear summand, lift a basis of the fibre and adjoin a basis of the
kernel of restriction. Flat base change of global sections to affine test
schemes makes these coordinates into a chart for the given representation.
Evaluation forgets precisely the kernel coordinates. It therefore has the
three asserted properties of a finite-dimensional affine space projection.

The motivation is the use of interpolation in Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
Lemma 5.3.2, p. 94, citing Lemma 4.7.2, pp. 64–65. The geometric
irreducibility here follows from the projection description before the
base change used in Lemma 5.3.2.
