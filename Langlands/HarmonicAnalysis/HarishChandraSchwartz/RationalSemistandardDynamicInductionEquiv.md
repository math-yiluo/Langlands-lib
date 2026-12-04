# Literal and dynamic normalized inductions of semistandard twists

`CocharacterPresentation.normalizedInductionEquivDynamic` uses the parabolic, radical and Levi point subgroup equalities of a cocharacter presentation. `normalizedInductionSubgroupCongrEquiv` transports the induction under these equalities. Its inducing pullback is along the literal Levi point identification, as is the pullback along `literalLeviHomeomorph`.

The specialization to unitary twists uses the restriction of the character to the representing centralizer. Both characters have identical values on the same Levi point, and the equivalence on the inducing carrier is its identity. The character restriction is the inverse of the canonical comparison of the two parameter tori because both preserve evaluation at each Levi point. These identities read the normalized induction of the semistandard twisted section in the dynamic picture used for Waldspurger V.1.1.

`isNormalizerRegular_twistDynamic_iff` transfers the normalizer-regularity condition along the equivalence of the inducing actions. The Levi subgroups are equal in the ambient point group, so the two conditions refer to the same literal normalizer.

`dynamicCharacterEquiv_changeAnchor` proves the same character evaluation after changing between two dynamic centralizer presentations of the literal Levi. The isomorphism of the two representing schemes commutes with their inclusions in the ambient group.

`characterRestrict_conjugateChange` applies that change of anchor after a compact Weyl conjugation. It gives the same parameter as conjugating the literal character and restricting it to the target centralizer. `dynamicConjugateInducingEquiv` uses equality of the inverse-conjugated ambient points to identify the two corresponding inducing actions on the same carrier. `dynamicInducingPullbackEquiv` identifies the dynamic inducing object used by the Weyl section charts with the pullback used by the source scalar.

`dynamicInducingLeviNormalization` uses that last equivalence to carry the inducing object in the quotient Haar normalization to the section chart. The center, quotient and Haar measure are taken from the literal normalization, so the measure comparison remains the original one.

The comparison in the reverse direction is `pullbackDynamicInducingEquiv`. Both maps act as the identity on the carrier. [Comparison at a source compact](RationalSemistandardComparisonDataAt.md)
