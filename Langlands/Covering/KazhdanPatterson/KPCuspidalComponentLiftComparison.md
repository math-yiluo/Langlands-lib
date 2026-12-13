# Comparison of local components and lifted distributions

`KPCuspidalComponentEquivalenceStatement` is a consequence of the isotypic definition of `IsCuspidalRealizationLocalComponent` and the comparison lemma in `CuspidalCommonLocalSupport`.

Let $K$ be a number field with compact `AdeleQuotient K`, $S$ a cuspidal operator realization for $\mathrm{GL}_{r+1}$, and $v$ a finite place. Consider two irreducible complex representations on the completion defined by the absolute value at $v$, with carriers in `Type`. Suppose the pullbacks of both by the same ring isomorphism from `FiniteCompletion K v` are local components of $S$. Then the two representations are equivalent. This is algebraic and requires no continuity assumption on the isomorphism.

## Proof and application

`kpCuspidalComponentEquivalence` pulls both actions back along the surjective entrywise map of general linear groups. They remain irreducible. A nonzero intertwiner from the first pullback to the local restriction makes that restriction nontrivial. Both isotypic parts are the entire restriction. The comparison lemma `nonempty_equiv_of_isotypicPart_eq_top_of_nontrivial` gives an equivalence of the pullbacks, and surjectivity makes the same linear equivalence equivariant over the absolute-value completion.

`kpCuspidalComponentLiftDistribution_eq` gives a conditional consequence for the character comparison. Let two cover representations be related by `IsKPCharacterLift` to linear components of the same $S$ as above. Fix the cocycle, pairing, twist and faithful coefficient character. The local splitting data may differ if they induce the same topology. **Assume local injectivity for this pair** in the following sense. With both character relations using the first splitting data, equivalence of the linear actions implies equivalence of the cover actions.

The lift relations give irreducibility on the linear side. Equality of topologies lets the second lift relation use the first splitting data, since only the topology and its properties enter the relation. Applying the assumed implication to the linear equivalence yields a cover equivalence. `Character.distribution_eq_of_equiv` now gives equality of the character distributions on all Schwartz–Bruhat functions for any common Borel structure and Haar measure, with admissibility for that topology. This argument leaves the local injectivity premise to a separate local character theorem.
