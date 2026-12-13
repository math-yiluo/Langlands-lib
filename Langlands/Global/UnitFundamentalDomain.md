# Counting quotients from a unit fundamental domain

`LeftCosetSpace.HasUnitFundamentalDomain` means that the subgroup acting on the left has a fundamental domain of measure one. For a discrete subgroup of a locally compact Polish group with left Haar measure, this is equivalent to unit mass of `discreteQuotientMeasure`. Indeed the subgroup is countable and all its fundamental domains have the same measure. The chosen Borel domain therefore has measure one as well.

Every inverse image of the chosen domain under right translation is another fundamental domain, since right translation commutes with the subgroup action. Comparing its mass with the modular character formula in `ModularCharacter.map_mul_right_eq_smul` shows that the modular character is trivial. Thus left Haar is also right invariant.

`exists_compatible_count_of_unitFundamentalDomain` now applies `discreteQuotientMeasure_isCompatible` to obtain a quotient of mass one with counting measure along the subgroup. The equality of Borel measurable structures lets the result use any Borel presentation of the left quotient.
