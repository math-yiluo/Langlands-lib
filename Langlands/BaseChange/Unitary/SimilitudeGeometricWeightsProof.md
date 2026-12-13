# The multiplicity of a stable geometric term

`similitudeGeometricWeights` proves `SimilitudeGeometricWeights`. It implements the counting and cancellation in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), (6.14), (6.17) and (6.22), pp. 288–291, using translations of the obstruction group in place of a sum of characters.

Fix the fields, cohomology maps and obstruction in `SimilitudeNormFibreCohomology`. The localization kernel has order $d$. Ordinary and twisted conjugation preserve their respective selection predicates by `SimilitudeAdelicClassInvariance`. For the twisted assertion the generator acts with period dividing $l$ by the cyclic datum.

* On the ordinary side `sum_geometricTerms_eq_sum_lifts` groups the selected terms by adelic class. `downstairsLifts` gives the same multiplicity $d$ for each summand. Factoring it out with the rational quotient volume gives the ordinary identity.
* On the twisted side `upstairsLifts` gives multiplicity $d$ for trivial obstruction and zero otherwise. The upper cocentre kernel has order $e=\gcd(2,n,l)$, hence $e$ divides two. For $e=1$ the identity permutation realizes every translation. For $e=2$, both $n$ and $l$ are even. `weight_variation` extracts from `stabilizerVariation` a permutation for each translation and representatives with unchanged local classes away from the stabilizing place. Their orbital values agree by hypothesis. Thus `sum_geometricTerms_of_obstruction` applies, giving the factor $dV_{\mathrm{real}}/e$.

The argument uses only the finite supports in the stable orbital sums, and it applies to an empty twisted fibre as well.
