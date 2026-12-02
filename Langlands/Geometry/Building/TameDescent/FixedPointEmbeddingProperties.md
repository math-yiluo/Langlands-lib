# Uniqueness and parahoric comparison for fixed-point maps

The theorems use `MaximalUnramified.IsFixedPointEmbedding` for reduced
building data over \(K = F^{\mathrm{ur}}\). The two maps in the uniqueness
argument have the same group homomorphism and the same action on the ambient
building.

## Uniqueness

In the proof of Theorem 12.7.1, Kaletha–Prasad seek a unique equivariant
polysimplicial isomorphism between the reduced building \(B(G)\) and the
fixed-point building (printed pp. 458–459). The proof of
`IsFixedPointEmbedding.unique` uses the common fixed-point image and the
apartment clause of the formal statement.

1. For a vertex \(x\), `eq_of_isVertex` writes \(\iota'(x)=\iota(y)\) using
   the common image. The one-stabilizer of \(x\) fixes \(y\) by the
   equivariance of both maps and the injectivity of \(\iota\).
   `vertex_fixed_of_commonApartments` shows that this stabilizer has
   singleton fixed locus, so \(y=x\).
2. On any apartment, the maps have the form \(k\cdot\alpha\) and
   \(k'\cdot\alpha'\) in the ambient apartment charts, with \(\alpha\) and
   \(\alpha'\) affine. At two points of agreement the element \(k^{-1}k'\)
   carries the \(\alpha'\)-images to the \(\alpha\)-images.
   `KPApartmentData.smul_apartmentMap_lineMap_of_two_eq` transports the
   corresponding segment with the same affine parameter. Thus agreement
   passes to the whole segment.
3. `AffineRootSystem.forall_of_isVertex_of_lineMap` transports the affine
   root system to its real translation space and applies
   `convexHull_facetClosureVertexFinset`. The set of transported points
   where the maps agree is convex by the segment argument and contains the
   vertices of each facet closure. It therefore contains every point of
   the source apartment. The affine root system is supplied by
   `isAffineRootSystemWithRankZero_affineRoots`, including rank zero, and
   the translated apartments cover the reduced building.

## Parahoric comparison

`IsFixedPointEmbedding.smul_eq_iff` identifies the fixer of \(x\) with the
preimage of the fixer of \(\iota(x)\) under the rational point map for
\(\varphi\). `IsFixedPointEmbedding.hasZeroParahoricComparison` then assumes
\(\varphi(G(K)^0)\subseteq H(K)^0\) for the supplied zero data. It intersects
the fixer identity with \(G(K)^0\) and uses the assumed inclusion to insert
the condition \(\varphi(g)\in H(K)^0\). This gives the pointwise equality of
`HasZeroParahoricComparison`, the form of Theorem 12.7.1(3) described in
`FiniteGroupBuilding`.

The source is Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Theorem 12.7.1, printed pp. 458–459 (PDF pp. 489–490),
with the authors' corrections of 1 November 2024 to the first paragraph
on printed p. 459 (corrections PDF pp. 47–48).
