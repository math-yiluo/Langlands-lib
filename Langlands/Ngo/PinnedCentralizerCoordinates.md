# The comparison in pinned coordinates

This is a change of coordinates for the morphism of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemma 2.1.1, p. 30. Work over a
field satisfying `GoodCharacteristic` for the split pinning. For a
comparison extending regular transport, `pinned_sectionAt` shows that
acting by a lifted based root datum automorphism before evaluation gives
the same result as acting on the output. It also verifies that the new
input fixes the new Kostant representative. The test scheme is arbitrary.

The proof first tests the differential of a group endomorphism on affine
points. Functoriality of conjugation on the dual number kernel then proves
`vectorMap_adjointAction`. The pinned transformation laws for the
characteristic morphism and Kostant section give the transformation law
for their composite. Finally the split regular orbit and comparison
theorems give schematic dominance, smoothness and equivariance, so
`sectionFunctoriality` applies to the lifted automorphism.
