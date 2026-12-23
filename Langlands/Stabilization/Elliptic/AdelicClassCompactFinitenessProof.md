# Compactness and adelic conjugacy in a fixed stable class

`Langlands.Stabilization.Elliptic.adelicClassCompactFiniteness` proves `AdelicClassCompactFinitenessStatement`. Fix a strongly regular elliptic class $z$ in the reference group $J$ and an inner identification $e$ from $J$ to $G$. Write $A=\mathbb A_F$, $K=\bar F$ and $x=e.\mathrm{point}(z)\in G(K)$. The proof counts classes by local constancy on a closed subset of $G(A)$.

## Constructing the closed subset

`InnerIdentification.exists_closed_isLocallyConstant` starts with `regularGeometricOrbit`, which gives a reduced closed immersion $i:O\hookrightarrow G$ whose $K$-points map precisely onto the conjugacy class of $x$. Take $D$ to be the image of $O(A)$ in $G(A)$.

The following steps explain why this choice works.

1. The module `GeometricConjugacyCover` gives a faithfully flat quasi-compact orbit map after extension to $K$. Its formula shows on every $K$-scheme that conjugates of $x$ factor through $i$. By `adelicLocus_factors` in `AdelicOrbitMembership`, conjugacy after extension to $A\otimes_F K$ then implies membership in $D$. Only the inclusion of the adelic locus in $D$ is needed.
2. The same orbit map supplies local conjugators on tests over $K$. The lemma `image_on_tests` uses naturality of the inner identification to express the restriction of $x$ as the image of the chosen section of $J$. Its full centralizer in $J$ is the maximal torus specified by `z.rep.centralizer`. This torus is smooth with geometrically connected fibres. Since $\operatorname{Spec}K\to\operatorname{Spec}F$ is faithfully flat and quasi-compact, `ConjugacyRelation.projection` now shows that the scheme of conjugators over $O\times O$ is smooth and surjective over that base with geometrically connected fibres.
3. `ConjugacyRelation.closed_range` in `AdelicConjugacyTopology` uses Conrad's adelic openness theorem for the projection and the closed embedding on adelic points induced by $i$. It proves that $D$ is closed and the map $d\mapsto[d]$ from $D$ to conjugacy classes in $G(A)$ is locally constant.

## Finiteness

Let $C\subseteq G(A)$ be compact. Its preimage under the closed embedding $D\hookrightarrow G(A)$ is compact. The restricted class map is locally constant, so `IsLocallyConstant.range_finite` gives a finite set of conjugacy classes in $G(A)$. The forgetful map from `AdelicClasses F G (e.image z)` to all conjugacy classes is injective. For each class counted in the statement, a representative in $C$ lies in the adelic locus by the defining equality of its geometric adelic class. It therefore belongs to $D$ and exhibits the underlying class in the finite range. The required set is contained in the preimage of this range under the injection, proving finiteness.
