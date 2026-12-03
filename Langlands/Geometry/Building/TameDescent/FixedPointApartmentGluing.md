# Proof of the gluing of a fixed apartment chart

`Langlands.Geometry.Building.fixedApartmentChartGluing` proves
`FixedApartmentChartGluingStatement.{u}`. It applies
`MaximalUnramified.IsFixedApartmentChart.exists_fixedPointEmbedding`
to the given chart, building action and fixed-point representation.

## Fixed points on closed facets

`MaximalUnramified.smul_translatedApartmentMap_comp_eq_of_vertices_fixed`:
let \(a : A(S) \to A(S_H)\) be affine, \(h, g \in H(K)\) and \(p \in A(S)\).
Suppose \(g\) fixes \(h \cdot a(q)\) for every vertex \(q\) in the closure
of the facet of \(p\). Then \(g\) fixes \(h \cdot a(x)\) for every \(x\)
in that closure. The proof works in the translation space of \(A(S)\),
with the affine roots transported to it. The transported roots satisfy
the affine-root-system axioms in the form that also admits rank zero
(`isAffineRootSystemWithRankZero_affineRoots`,
`IsAffineRootSystemWithRankZero`, which covers every rank). The set of
\(v\) with \(g \cdot (h \cdot a(p + v)) = h \cdot a(p + v)\) is convex.
Indeed, \(g\) fixes \(h \cdot z\) exactly when \(h^{-1} g h\) fixes \(z\),
\(a\) preserves line maps, and an element fixing two apartment points
fixes the image of each point of the segment between them
(`smul_apartmentMap_lineMap_of_two_eq` in `ApartmentQuotientSegment`).
The facet closure is the convex hull of its finitely many vertices
(`AffineRootSystem.convexHull_facetClosureVertexFinset` in
`AffineFacetFiniteVertices`), so `convexHull_min` gives the claim.

## The gluing

`MaximalUnramified.IsFixedApartmentChart.exists_fixedPointEmbedding`.
Let \(G(K)\) act on \(B(H)\) through \(\varphi = j \gg c\). The chart
\(b(x) = h \cdot a(x)\) is \(N(K)\)-equivariant by `normalizer_smul`. The
reduced building of \(G\) is the apartment quotient for the family of
sharp fixers \(G(K)_x^\sharp\) of single points (`sharpFixerFamily`). To
lift \(b\) through it (`ApartmentQuotient.lift`), it suffices that each
\(G(K)_x^\sharp\) stabilizes \(b(x)\).

Let \(g \in G(K)_x^\sharp\) and let \(q\) be a vertex in the closure of
the facet of \(x\). By `sharpFixer_singleton_le_of_mem_facetClosure`
(`BuildingFacetIncidence`), \(g\) lies in the sharp fixer of \(q\). This
uses axiom AS4 for the affine roots,
`IntegerValuationBuildingData.affineRoot_mem_or_two_smul_mem`. That
sharp fixer lies in the one-stabilizer of \(q\)
(`sharpFixer_le_oneStabilizer`, `GenericVertexApartmentRigidity`). So
`vertex_fixed` shows that \(\varphi(g)\) fixes \(b(q)\), and the facet
lemma above shows that it fixes \(b(x)\).

Write \(\iota\) for the lift. Then
\(\iota(g \cdot x) = \varphi(g) \cdot h \cdot a(x)\) for \(g \in G(K)\) and
\(x \in A(S)\), and the four fields of `IsFixedPointEmbedding` follow.

- Injectivity: `ApartmentQuotient.lift_injective` applies, because any
  two points of \(B(G)\) lie in a common translated apartment
  (`commonApartments`) and \(b\) is injective. Here \(b\) is injective
  because \(a\) is, and because the apartment map of `BH` and translation
  by \(h\) are injective.
- Equivariance: the lift is a map of \(G(K)\)-sets.
- Image: a point \(\iota(g \cdot x) = \varphi(g) \cdot b(x)\) is
  \(\Theta\)-fixed. By
  `IsThetaBuildingAction.map_smul_of_fixedPointRepresentation`
  (`FiniteGroupChartAction`), each \(\rho(t)\) commutes with
  \(\varphi(g)\), and \(b(x)\) is fixed by `mem_fixed`. Conversely,
  `fixed_covered` writes each \(\Theta\)-fixed point as
  \(\varphi(g) \cdot b(x) = \iota(g \cdot x)\).
- Apartments: for the chart \(g \cdot A(S)\), take
  \(\varphi(g) h\), \(f\) and \(a\). The torus identity
  \(f \gg i_H \gg \mathrm{Int}(\varphi(g) h) = i_G \gg \mathrm{Int}(g) \gg \varphi\)
  follows from `torus_comp`, `GroupScheme.innerIso_mul_hom` and
  `comp_innerIso_hom_comp`. The latter says that conjugation by
  \(\varphi(g)\) after \(\varphi\) equals \(\varphi\) after conjugation
  by \(g\). The linear-part condition is `linear_comp`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), proof of
Theorem 12.7.1, printed pp. 458–459 (PDF pp. 489–490). The authors'
*Corrections and additions* (1 November 2024), Chapter 12, PDF
pp. 47–48, replace the first paragraph on printed p. 459: the passage
from vertices to facets uses the convex hull of the vertices of a facet,
as the facet lemma above does. The gluing uses the orbit presentation
of the building in Proposition 4.4.4 (printed pp. 182–183, PDF
pp. 213–214). That proposition allows the full point fixers
\(G(k)_x\), the natural fixers \(G(k)_x^\natural\) (Definition 2.6.20
defines \(G(k)^\natural\) as the image of \(G_{\mathrm{sc}}(k)\)) or
any family of subgroups between them. The sharp-fixer version, which
defines the reduced building in Lean as an apartment quotient, is
equation (7.6.2) in Remark 7.6.5 (printed p. 266, PDF p. 297). There
any family of subgroups between the sharp fixers \(G(k)_x^\sharp\) and
the full fixers is allowed. The gluing on
printed p. 459 compares the connected parahoric stabilizers
\(G(K)^0_x\) and \(G(K)^0_y\). The Lean proof instead descends along the
sharp-fixer family that defines the reduced building. It obtains the
required sharp-fixer condition at every apartment point from the vertex
hypothesis on one-stabilizers and the facet lemma above.
