# The regular pair correspondence for split triples

`Langlands.Stabilization.Elliptic.endoscopicPairCorrespondence` proves
`EndoscopicPairCorrespondenceStatement`, the isomorphism and multiplicity
assertions of Kottwitz (1986), Lemma 9.7, pp. 396–397, restricted to
triples with a split embedded extension.

Apply `GaloisTransfer.endoscopicPairCorrespondence` to `A.toGalois` and
the given preimage $z$. The construction `EllipticTriple.toGalois`
takes the embedded extension itself as the Galois L-group of the
endoscopic group, retaining its dual model. The strong classes, their
images and `ComesFrom` therefore agree by definition. Evaluating the
comparison at `B.toGalois` gives the transport criterion and uniqueness
for every split target $B$, since realization of an isomorphism and
`InnerRelated` also agree by definition.

For the fixed triple $A$, the automorphisms and the subgroup acting by
inner automorphisms have the same membership conditions before and after
`toGalois`. Consequently the quotient, the fibre and `OuterTransport`
reduce to the same types and relation. The proof keeps the equivalence
and its graph unchanged, together with finiteness and equality of
cardinalities. This specialization makes no assertion that a general
embedded extension splits.
