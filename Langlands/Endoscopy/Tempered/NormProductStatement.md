# Geometric norms and rational classes in a direct product

`Langlands.Endoscopy.Tempered.DirectProduct.NormProductStatement` states a finite product consequence of the norm description of Kottwitz and Shelstad (KS). It identifies geometric matching, the strongly G-regular locus, stable classes and the two systems of rational representatives. It works over a field $F$ of characteristic zero. The comparison uses no topology.

## Inputs

A `Geometry` gives three quasi-split groups in scheme coordinates, a twist $\theta$ of finite geometric outer order on $G$, the [norm chart](../SimultaneousTransfer/GeometricNorm.md) for $G$ and $H$, and an [auxiliary extension](../SimultaneousTransfer/Auxiliary.md) $J\to H$ with rational lifts. Both target twists are the identity. Use the group part of the z-pair for $J$, possibly the identity extension. The chart supplies geometric pinnings, origins $e,e'$ and a map $\xi$ from the source torus onto the target torus with kernel given by twisted differences. For the KS map take the chart realizing the isomorphism of the coinvariant torus with the endoscopic torus in §3.3. In the pinned group case one takes unit origins. The statement uses this geometric information directly and does not construct a chart from an L-embedding.

`Geometry.UniqueClass` is the single-chart conclusion of `SimultaneousTransfer.NormClassStatement`. For fixed geometric target any two related geometric sources are twisted conjugate. This is the uniqueness in the geometric norm map of KS Theorem 3.3.A. It is an explicit hypothesis. `ClassLists` takes the single-factor finite systems of representatives as further inputs, using [IsClassSystem](CycleDescentStatement.md). No hypothesis on the corresponding lists for the product is needed.

## Product in point coordinates

Use Cartesian products over $F$ and over its algebraic closure. A cycle permuted by the twist is one factor here. The construction applies unchanged to an ordinary or pinned outer-twisted classical group and to a family of cyclic general linear groups with their respective twists. It uses the groups over $F$ after any restriction of scalars. The Galois action within a factor and the length of its cycle are unrestricted by the comparison.

In `productChart` the two equations use one torus tuple $t$. The source is the twisted conjugate by $x$ of $(t_i e_i)_i$ and the target is the conjugate by $z$ of $(\xi_i(t_i)e'_i)_i$. The convention is $x^{-1}p\theta(x)$. These are equations between geometric points of product groups. In particular the source elements in this chart are twisted semisimple, since before conjugation they preserve the pinned Borel and torus. `productMatches` takes points over $F$, projecting from $J$ to $H$ on the target side and extending scalars on both sides.

KS §3.3 tests strong twisted regularity of a twisted semisimple point by commutativity of its **full** geometric centralizer. This distinction matters even for transpose-inverse on odd-dimensional general linear groups (KS p. 28). `AbelianStabilizer` tests this on geometric points. `Geometry.Strong` and `productStrong` ask for a geometric source in the chart with this property. One such witness suffices by geometric uniqueness and conjugacy invariance. Strong G-regularity of an auxiliary point is tested downstairs. No source point over $F$ has been required at this stage.

The statement identifies the product chart, commutativity test, strong locus, rational matches and both geometric conjugacy relations with their respective componentwise conditions. On the strong locus these conjugacy relations on rational points give stable classes in the sense of KS p. 29. On the target they are computed upstairs in $J$. For a fixed target with a match, the entire rational matching set is precisely the twisted stable class of that match.

Finally, `ProductLists` asserts completeness and absence of repetitions up to **rational** conjugacy in each product list. Parameters range over all tuples of strongly G-regular target points, identified with the strong product locus by the earlier equivalence. A target has no rational match exactly when some source list is empty. The formulation also allows the empty family of factors, whose product has one empty tuple.

## Sources

* KS, *Foundations of twisted endoscopy*, `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.2 Lemma 3.2.A and (3.2.2) pp. 26–27, §3.3 Theorem 3.3.A p. 27, Lemma 3.3.C and the stable class and z-pair conventions pp. 28–29.
