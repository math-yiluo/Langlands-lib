# A compact real algebraic model of complex projective scheme points

`Langlands.AlgebraicGeometry.PointTopology.ComplexProjectiveAlgebraicModel`
shows that the space of complex points of a closed subscheme of complex
projective space, with the Library's scheme point topology, is homeomorphic to
a real algebraic set, and deduces finite triangulations of the complex point
spaces of H-projective schemes over `ℂ` from the compact real algebraic
triangulation statement.

## Main declarations

- `normalizedOuterProduct_mem_projectiveMatrixColumnLocus_iff`: for a set `S` of
  homogeneous complex polynomials and a nonzero vector `z`, the matrix
  `normalizedOuterProduct z` lies in `projectiveMatrixColumnLocus S` if and only
  if every polynomial of `S` vanishes at `z`.
- `homogeneousVanishingPolynomials n Z`: the homogeneous members of the
  vanishing ideal of a set `Z` of points of `ProjectiveSpace ℂ n`.
- `complexProjectivePointAlgebraicModel n i`: for a closed immersion
  `i : X ⟶ Over.mk (projectiveSpaceToSpec ℂ n)` of schemes over `Spec ℂ`, there
  is an ideal `I` of real polynomials in the variables
  `ComplexMatrixCoordinate (Fin (n + 1))` such that the complex points of `X`
  with the scheme point topology are homeomorphic to `MvPolynomial.zeroLocus ℝ I`.
- `finiteTriangulation_complexProjectivePoints h X hX`: given the statement
  `CompactRealAlgebraicTriangulationStatement` (`h`) of
  `Langlands.Topology.CompactRealAlgebraicTriangulation`, the complex points of
  every `X` over `Spec ℂ` with `IsHProjective X.hom` admit a `FiniteTriangulation`
  for the scheme point topology.

## Proof

Every column of `normalizedOuterProduct z` is a scalar multiple of `z`, with a
nonzero scalar for some column, so for homogeneous polynomials vanishing on all
columns is equivalent to vanishing at `z`. A complex point of projective space
lies in the closed support of `i` exactly when all homogeneous polynomials of
the vanishing ideal of that support vanish at its coordinates (projective
zero-locus formula). Such a point lifts along the closed immersion: its
pullback along `i` is a surjective closed immersion into the spectrum of `ℂ`,
which is reduced, hence an isomorphism. Composing with `i` and
`complexProjectiveMatrix` therefore maps the complex points of `X` bijectively
onto `projectiveMatrixColumnLocus` of these polynomials, which is a real zero
locus by `exists_realZeroLocus_projectiveMatrixColumnLocus`. The map is
continuous (`continuous_complexProjectiveMatrix` and continuity of composition
with `i`), the point space of `X` is compact
(`compactSpace_schemePointTopology_of_isHProjective`) and the target is
Hausdorff, so it is a homeomorphism. For the triangulation, the real zero locus
is compact, and the statement `CompactRealAlgebraicTriangulationStatement`
triangulates it.

The real algebraic model uses the complex analogue of the embedding of real
projective space by the symmetric matrices `(x_i x_j)` of unit vectors that
Łojasiewicz gives in the remarks after Theorem 4 of *Triangulation of
semi-analytic sets* (Ann. Scuola Norm. Sup. Pisa, 1964), printed p. 464. The
triangulation uses the compact case of his Theorem 3 on that page, in the form
of the Library statement `CompactRealAlgebraicTriangulationStatement`: a
compact real algebraic set is a closed bounded semialgebraic set.
