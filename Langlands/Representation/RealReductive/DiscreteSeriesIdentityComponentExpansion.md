# Weyl expansion from an identity-component constituent

`exists_weylAlternatingExpansion_of_identityComponent_character_sum` transfers an elliptic Cartan character formula from a constituent on the identity component of `⁰G` to an ambient character. The input numerator is defined on the part of the ρ-cover above the identity component. Its Weyl sum ranges over the classes represented by normalizer elements in that component. The transfer uses a central scalar character and a pointwise comparison of the ambient character with a sum of conjugates of the constituent character.

The proof selects coset representatives in the Cartan normalizer. The projection of each corresponding Weyl action is inverse conjugation by that representative, so the constituent character values form the component sum in `exists_weylAlternatingExpansion_of_component_formula`. The reciprocal of the scalar in the character comparison gives the normalization of this sum.

Every central Cartan element that belongs to the identity component acts by the same scalar on the constituent as on the ambient representation. Central translation of regular characters supplies the common covariance used by the component formula. That formula extends the numerator to the full ρ-cover and gives the Weyl sum on its regular locus.

`exists_weylAlternatingExpansion_of_identityComponent_constituent` specializes the transfer to an irreducible unitary restriction to `⁰G`. Schur's lemma supplies the central character and `exists_identityComponent_character_sum` supplies the pointwise comparison.
