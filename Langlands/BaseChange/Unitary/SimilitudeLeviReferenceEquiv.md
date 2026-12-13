# The regular centralizer in product coordinates

`productCentralizerEquiv` starts with a group chart $D$ onto a product of linear factors and a last group. It allows each leading factor to be expressed in its own field coordinates. The last subgroup is specified by the condition of commuting with the last coordinate. Inverting the field charts and then $D$ identifies the product of these centralizers with the centralizer of the original element. The proof checks commutation componentwise, restricts the continuous group isomorphism by `subgroupContinuousMulEquiv`, and separates the subgroups by `piSubgroupHomeomorph` and `prodSubgroupHomeomorph`.

For an element of a standard Levi which is regular semisimple in the ambient similitude group, `leviReferenceInclusion` identifies the Levi centralizer with the ambient centralizer. Its inverse uses `mem_standardLevi_of_commute` from `SimilitudeOrbitalDescent.RegularCommutant`.

Combining these constructions with `leviProductEquivMiddle` gives `middleReferenceEquiv` from `LeadingReference` times the smaller similitude centralizer. With `leviProductEquivMultiplier`, the final factor is abelian, so `multiplierReferenceEquiv` uses all of the multiplier group. The two value formulas describe the element in the ambient group by the inverse product chart followed by inclusion.
