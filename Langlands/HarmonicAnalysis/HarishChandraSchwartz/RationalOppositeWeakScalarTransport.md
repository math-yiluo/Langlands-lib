# Transport of the scalar weight at unitary characters

For connected reductive groups, `rationalUnitaryValue_functionFieldEquiv_apply` shows that transport of a unitary-regular rational function through a group-scheme isomorphism preserves its value at the transported unitary character. The proof transports one regular fraction at the original character and evaluates the numerator and denominator at the new character.

`OppositeScalarData.reciprocalValue_conjugateChange` applies this result to the inverse canonical scalar for a connected reductive group over a nonarchimedean local field. For a point of the fixed compact open subgroup and a second parabolic with the conjugated Levi, the opposite scalar identities under conjugation and under change of parabolic transport the rational function. The change of parabolic uses the compact splitting for the two opposite pairs and admissibility and finite length of the inducing representation.

`OppositeScalarData.scalar_eq_of_equiv` uses the scalar twist identity at the unit character to compare equivalent inducing representations at the same opposite pair and compact normalization.

The nonempty convergence regions ensure that the two continuation denominators are nonzero regular functions. Their nonzero loci have dense open intersection on the unitary characters. Inversion preserves that property for the parameters used by the continued dual operator.

`OppositeScalarData.reciprocalValue_contragredient` instead uses the identity for the scalar of the smooth dual of an admissible representation with an invariant positive definite form. The compact is stable under both Levi projections. The scalar identities transport regularity of the inverse and give the proposed values on every unitary character, with the parameter inverted for the dual.

These are value forms of Waldspurger IV.3, formulas (1) and (3), and the contragredient symmetry of the Plancherel weight in V.2.1, used in the weighted weak expansion of Corollary V.2.3. [La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
