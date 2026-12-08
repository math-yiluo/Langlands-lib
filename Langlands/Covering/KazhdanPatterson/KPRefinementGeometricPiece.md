# A geometric Jacquet piece on specified block refinements

Let \(F\) be a non-archimedean local field, and fix a locally split
cocycle cover of \(\mathrm{GL}_r(F)\) by the \(n\)-th roots of unity
with \(n\) nonzero in \(F\). Given source and target block refinements
and a cover element \(g\) conjugating the source fine Levi to the
target fine Levi, `kpRefinementGeometricPiece` takes a smooth complex
representation of the source coarse Levi. It forms its normalized
relative Jacquet module on the source fine Levi, transports it by
conjugation by \(g\), and induces it with normalization to the target
coarse Levi.

Fix a faithful coefficient character \(\epsilon\) and a smooth
\(\epsilon\)-genuine representation \(\tau\) of the source coarse Levi.
For a minimal Weyl representative `w` whose two intersection shapes
are the flattened refinements, `exists_kpRefinementGeometricPiece_isSubquotient`
gives a lift \(g\) for which the piece is an actual subquotient of the
normalized target Jacquet module of the normalized induction of \(\tau\)
to the full cover. The geometric lemma supplies the grade at `w`.
Levi membership identifies its source and target roots, and comparison
isomorphisms transport the grade and the Jacquet module to the specified
Levi coordinates.

This is the single-piece form of Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers
of the general linear group over a non-archimedean local field*,
Proposition 5.7, p. 1071, with the piece written in block-refinement
coordinates. The fixed genuine character is in §4.1, p. 1063.
