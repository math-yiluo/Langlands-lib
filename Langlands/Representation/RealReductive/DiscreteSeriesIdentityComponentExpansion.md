# Weyl expansion from an identity-component constituent

`exists_weylAlternatingExpansion_of_identityComponent_constituent` transfers an elliptic Cartan character formula from a constituent on the identity component of `⁰G` to an ambient character with irreducible unitary restriction to `⁰G`. The input numerator is defined on the part of the ρ-cover above the identity component. Its Weyl sum ranges over the classes represented by normalizer elements in that component.

The proof uses `exists_identityComponent_character_sum` with coset representatives in the Cartan normalizer. The projection of each corresponding Weyl action is inverse conjugation by that representative, so the constituent character values form the component sum in `exists_weylAlternatingExpansion_of_component_formula`. Inverting the nonzero scalar in the character comparison gives the normalization of this sum.

Schur's lemma supplies a circle-valued character for the action of the central Cartan elements on the ambient representation. Every element of this centre that belongs to the identity component acts by the same scalar on the constituent. Central translation of regular characters therefore supplies the common covariance used by the component formula. That formula extends the numerator to the full ρ-cover and gives the Weyl sum on its regular locus.
