# Value group and integral scalars after completion

`Langlands.LocalGalois.Separable.UnramifiedCompletion.completedValuation` proves `CompletedValuationStatement`. This supplies the scalar valuation for the integral groups in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.1 and Proposition 8.2.5, printed pp. 143–144.

For $0\ne x$ in the completion choose $y$ in the dense unramified field with $|x-y|<|x|$. Ultrametricity forces $|y|=|x|$. By `fixedFieldValuesFromBase`, this norm already occurs in the base field. Zero has the same property. This proves surjectivity on value groups with zero, while strict monotonicity gives injectivity.

The resulting order isomorphism identifies the value group with zero with that of the local field, hence with the multiplicative integers with zero adjoined. This gives discreteness. On units the comparison gives a nontrivial cyclic value group for the canonical valuation, so `Valuation.valuationSubring_isDiscreteValuationRing` applies. Finally `completedFieldAut_isometry` preserves the norm since the automorphism fixes zero, and `completed_integer_iff` translates this into preservation and reflection of integral membership.
