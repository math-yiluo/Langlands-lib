# Comparison of regular characters on the identity component of ⁰G

`weylDiscriminant_identityComponent` compares the coefficients of the characteristic polynomial of the adjoint action. The Lie algebra is the same on the identity component, so the two coefficient families and the least indices with a nonzero coefficient there agree. The character comparison uses `isRegular_identityComponent_iff` to identify the regular loci.

`identityComponent_character_sum_of_compressionTraceSum` compares a regular character on ⁰G with the regular character of an invariant closed subspace on its identity component. It takes a bounded retraction and a scalar identity for the sum of the compressed traces along a coset section.

A smooth compactly supported test on the identity component extends by zero to ⁰G and then by split equivariance to the ambient group. Conjugating this test gives the tests for the constituent traces. The homeomorphism `zeroGroupIdentityComponentHomeomorph` identifies the norm-one subgroup of the identity component with the entire component, and the inclusion pushes the pulled-back measure forward to the measure used for those tests. The integrated trace identity gives equality against all such tests. Separation by smooth tests gives almost-everywhere equality, and continuity on the open regular locus gives pointwise equality there.

`exists_identityComponent_character_sum` obtains the retraction and trace scalar in the irreducible unitary case from the orthogonal projection. It uses the same scalar for every choice of representatives.

This is the character comparison from finite-index restriction and the trace realization of regular characters. The sum over all cosets includes the multiplicity from the stabilizer of the chosen constituent.
