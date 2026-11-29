# Smoothness of the norm-one projection and comparison of slices

`groupSchemePositiveQuotientSmoothness` proves
`GroupSchemePositiveQuotientSmoothnessStatement`. Write \(p\) for
`normOneProjection` attached to the central split torus \(T\) and its
splitting \(e\).

## The archimedean projection

The image of `positivePointMap` has trivial finite component
(`RepresentationGrowth.finite_positivePointMap`), so \(p\) preserves the
finite component \(1\) of a pure infinite point
\(\operatorname{ofInfinite}(a)\). Hence the infinite component of
\(p(\operatorname{ofInfinite}(a))\), paired with the finite component \(1\),
is \(p(\operatorname{ofInfinite}(a))\) itself. This gives the map
\(p_\infty\) into `infiniteNormOneSubgroup` and the asserted equality
`infiniteNormOneInclusion (p_∞ a) = p (ofInfinite a)`.

## Smoothness of the projection

The projection associated to any torus splitting kills the positive image
(`normOneProjection_positivePointMap`) and fixes the norm-one factor
(`normOneProjection_normOne`). By the product decomposition
`positivePointMap_mul_normOneFactor`, the projection for \(e\) therefore
equals the projection for the splitting \(e'\) indexed by
`ULift (Fin r)`, \(r = |I|\), obtained from \(e\) by reindexing the
exponent lattice.

In the coordinates of \(e'\) the central factor of
\(\operatorname{ofInfinite}(a)\) is `logarithmicPoint` evaluated at real
coordinates \(t(a)\). The \(j\)-th coordinate is the logarithm of the norm
of the lifted ambient character `characterIndexLift` of the \(j\)-th
coordinate character, multiplied by the inverse of the character-restriction
index and divided by the degree \([F:\mathbb Q]\). The archimedean
character logarithm is smooth (`contMDiff_log_characterNorm_ofInfinite`),
so \(t\) is smooth, and the infinite component of the exponentiated
central point is smooth in \(t\) (`contMDiff_infinite_logarithmicPoint`).
Inversion and multiplication in the Lie group \(G(F_\infty)\) then give a
smooth ambient representative \(a \mapsto (p_\infty a)\) of the projection.
Continuity into the subtype topology and the immersion of the supplied
`NormOneLieAtlas` give smoothness of \(p_\infty\) into the embedded
norm-one atlas.

## Comparison of the two slice conditions

Both directions use `isPlotSmooth_iff_contMDiff`, which identifies
plot-smoothness on the full archimedean group with manifold smoothness.

- Suppose every full slice \(a \mapsto f(p(a,b))\) is smooth. For a
  norm-one point \(x\), the norm-one slice
  \(a \mapsto f(x \cdot \operatorname{ofInfinite}(a))\) is the full
  slice at the finite component of \(x\), composed with the inclusion of
  the embedded norm-one group and left translation by the infinite
  component of \(x\); here \(p\) fixes the norm-one point
  \(x \cdot \operatorname{ofInfinite}(a)\).
- Conversely, for a finite point \(b\), multiplicativity of \(p\) and
  \((a,b) = \operatorname{ofFinite}(b) \cdot \operatorname{ofInfinite}(a)\)
  show that the full slice \(a \mapsto f(p(a,b))\) is the norm-one slice
  through \(p(\operatorname{ofFinite}(b))\) composed with the smooth map
  \(p_\infty\).

## Source

The product and quotient conventions come from Getz–Hahn,
*An Introduction to Automorphic Representations* (2024), §2.6,
equations (2.19)–(2.22) and Lemma 2.6.2, printed pp. 68–69
(PDF pp. 85–86): the norm-one group \(G(\mathbb A_F)^1\), the positive
split centre \(A_G \le G(F_\infty)\), and, for reductive \(G\) over a
number field, the decomposition \(G(\mathbb A_F) = A_G\, G(\mathbb A_F)^1\)
with \(A_G \cap G(\mathbb A_F)^1 = 1\). The theorem uses the Library's
version of this decomposition for the positive image of the supplied
central split torus, `positivePointMap_mul_normOneFactor`, under the
hypotheses of the statement. The smoothness comparison applies to the
archimedean factor \(C_c^\infty(A_G\backslash G(F_\infty))\) of the tests
in §9.1, equation (9.2) and the following paragraph, printed pp. 239–240
(PDF pp. 251–252). The book does not state the comparison of slices
itself; the theorem derives it from the product description on the
Library's adelic and Lie-group carriers. The retained PDF is
`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
