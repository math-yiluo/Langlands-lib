# Canonical cyclic gradings for unramified similitude groups

`UnramifiedSimilitudeDatum.hasCanonicalGrading` and `levi_hasCanonicalGrading` give the grading for Labesse (1990, Proposition 7′) on the upper group and each standard Levi extended from the base. The latter is stated for any upper shape equal to the extended one. Both results take invertibility of two in the upper field as an explicit hypothesis.

The proof uses `PrincipalSeriesCyclicMatrix` and the same cell factorizations and inverse-transpose automorphism as `SimilitudeJacquet`. The full group and Levi use their respective permutation representatives from `PrincipalSeriesPermutationRepresentatives`. The cyclic action induces the specified action on the Weyl quotient by construction. The coefficient ring automorphism preserves the equation $a^2=a$ on each matrix entry, so the permutation representatives transform equivariantly. Continuity restricts to the stable Levi subgroup.

For the Levi form of the Iwasawa property, `isIwasawa_restrict` uses the inclusion `restrictedBorelInclusion`. The two Levi projections agree under inclusion by uniqueness of the radical-times-torus decomposition. Thus integrality of the torus projection follows from the ambient group. The decomposition into a Borel element and a level element inside the Levi comes from `exists_mul_mem_B_of_mem_standardLevi`.
