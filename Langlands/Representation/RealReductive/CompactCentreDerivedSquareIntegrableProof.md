# Proof of the square-integrability comparison

The comparison formalizes the compact central product argument of Borel–Wallach (2000), II.5.4, printed p. 41.

The equalities identifying the two norm-one subgroups with their full groups
give multiplicative homeomorphisms. The proof pulls back the ambient Haar
measure along one homeomorphism, applies `CompactCentreDerivedProduct.haar_product`
on the norm-one groups, and pushes the resulting measure on the derived
subgroup forward along the other homeomorphism. The product pushforward is
then the original Haar measure under `derivedCentreMultiplication`.

The identity component of the centre is abelian, and multiplication with its
identity is injective on the derived group. The projection of the covering
kernel to the torus is finite. The faithful linear realization of the
compact torus gives extension of its finite subgroup characters by
`Langlands.Archimedean.finiteSubgroupCharacterExtension`. The existence
equivalence follows from `finiteCentralProductSquareIntegrable` for the
Haar measures just constructed.
