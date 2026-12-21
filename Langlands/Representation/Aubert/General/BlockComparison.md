# Gluing comparisons on components

`SmoothRep.glueBlockIsos` is a categorical lemma for comparing two
additive functors on a full subcategory of smooth representations. It
uses a finite decomposition of the ambient category. Each object of the
subcategory comes with isomorphisms between the two images of each of
its components. If those isomorphisms commute with the component maps of
every morphism of the subcategory, the two restrictions are naturally
isomorphic. The target can be any preadditive category.

For the proof, write $p_i$ and $j_i$ for the projections and inclusions
of the chosen decomposition. Testing on every inclusion proves that
$\sum_i j_i p_i$ is the identity. An additive functor preserves that
sum, so the images of the inclusions are jointly epimorphic.
`fromBlockMaps` sums the component maps after precomposition with the
images of the projections and postcomposition with the images of the
inclusions. Orthogonality gives the formula for its composite with each
inclusion. Testing on those inclusions proves the inverse identities and
naturality.

This extends the support comparison for the Aubert functor to groups of
components, as needed for the rank subcategories in AGIKMS v3, Appendix
B, §B.2, pp. 158–159. The gluing lemma follows from the coproduct and
additivity laws alone.
