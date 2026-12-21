# Recovering the source from the tempered coefficient

`goodPartSource` first reads the natural coefficients from each single irreducible class of tempered induction. It applies [the Aubert comparison](GoodPartAubertProof.md) to get the reindexings of occurrences, uniqueness of the source of each tempered label and compatibility on generators. Rewriting a smaller assigned label by the reindexing exhibits its actual induction as the dual of the one tempered constituent.

`InducesClass.unique` composes intertwining isomorphisms through the same induced representation and uses the irreducible isomorphism class criterion. Thus the induced class equals the given larger label exactly when their two preimages under the injective duality agree. This is equivalent to nonvanishing of the tempered induction coefficient. The two reindexings transport uniqueness and character agreement across this equivalence.
