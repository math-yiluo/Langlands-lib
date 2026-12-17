# Conjugation into the negative Borel Lie algebra

Theorem `Langlands.Ngo.exists_adjoint_mem_nonpos` gives a reduction to the
negative Borel for the regular orbit problem. Let \(G\) have a split pinning
\(p\) over a field \(k\) satisfying `GoodCharacteristic k p.base`, and let
the given action on its Lie vector scheme represent the adjoint action.
For every algebraically closed extension \(K/k\) and \(x\in\mathfrak g(K)\),
some \(g\in G(K)\) carries \(x\) into the \(K\)-span of the images of the
nonpositive principal grades over \(k\). This step applies to singular
elements as well.

The motivation is geometric homogeneity in Ngô, *Le lemme fondamental
pour les algèbres de Lie* (2010), Lemma 1.2.3 on p. 10, used in the proof
of Lemma 2.1.1 on p. 30. The reduction here is an auxiliary argument
using the flag variety.

## The negative Borel and the grading

`negativeBorelLie_eq_iSup` applies the dynamic Lie decomposition to the
opposite of the positive cocharacter. The zero weight space is the Lie
algebra of its centralizer. For every root, its weight under the opposite
cocharacter is positive exactly when its height is negative, since the
scale in the pinning is positive. Grouping these root spaces by height
gives the strictly negative grades. Adding grade zero gives the required
Lie algebra.

## Closedness of the union of conjugates

For a parabolic \(i:P\hookrightarrow G\), write \(j=di\) and
\(q:G\to Q=G/P\). The map of Lie vector schemes \(j\) is a closed
immersion. Indeed the injective map of vector spaces over the ground
field admits a linear left inverse. Extending it to the Lie kernels over
test algebras gives a natural retraction, represented by evaluating on
the universal vector. The section of this separated retraction is closed.

`BorelCoverage.conjugation_closed` studies the image of
\[
 (h,y)\longmapsto (q(h),\operatorname{Ad}(h)j(y))
 \quad\text{in } Q\times\mathfrak g .
\]
Its inverse image under \(q\times 1\) consists of pairs \((g,x)\) with
\(\operatorname{Ad}(g^{-1})x\in j(\mathfrak p)\). To prove the equality
of sets, `BorelCoverage.exists_geometric_point_over` lifts each scheme
point to the algebraic closure of its residue field, with the base field
structure induced by the scheme's structure morphism. The maps defining
the images are locally of finite type, so membership
admits a lift over that field. If \(q(h)=q(g)\), then \(g^{-1}h\)
comes from \(P\), and equivariance of \(j\) proves the condition.
Conversely one may take \(h=g\).

This inverse image is closed. The smooth surjection \(q\times 1\) is a
quotient map on underlying spaces, so the image in \(Q\times\mathfrak g\)
is closed. Its projection to \(\mathfrak g\) is closed by properness of
\(Q\) over \(k\).

## Density and lifting

For the negative Borel, the pinned torus factors through \(P\).
`Chevalley.dominance` supplies a conjugate of a toral vector over a
field extension whose evaluation on the coordinate algebra of
\(\mathfrak g\) is injective. The associated map on spectra has dense
image and factors through the conjugation map above. Closedness gives
surjectivity. Lifting a given \(K\)-point and taking the inverse of
the resulting group element conjugates it into the image of \(j\)
over \(K\). The scalar extension theorem for Lie kernels places this
image in the asserted span.
