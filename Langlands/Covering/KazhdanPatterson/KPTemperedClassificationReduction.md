# Reduction of the tempered classification to square-integrable data

`kpTemperedClassification_of_squareIntegrableData` proves the implication from three inputs to `KPTemperedClassificationStatement` (Zou, *Local metaplectic correspondence and applications*, Proposition 3.17).

* `KPEssentiallySquareIntegrableSegmentHeadStatement` realizes genuine irreducible essentially square-integrable representations of positive rank as segment heads.
* `KPSquareIntegrableProductTemperedStatement` supplies temperedness modulo the centre for the induced product, with every quotient Haar measure.
* `KPTemperedSquareIntegrableSummandStatement` gives a split inclusion of each genuine tempered irreducible of positive rank in such an induction.

The proof combines irreducibility for weakly unlinked products with the Langlands-head part of the multisegment classification of Kaplan, Lapid and Zou, Theorem 7.5. In particular no uniqueness assertion is required in the third input.

## From square-integrable factors to an ordered product

A square-integrable representation is essentially square-integrable by the trivial twist. Every block has positive size, so the first input supplies a segment and a head with the same rank and isomorphism class as the factor. The lemma `head_of_class` substitutes the rank equality and transports the head through the resulting smooth isomorphism. The one-block product theorem, in `singleton_isCosocleProduct_hilbertFamily`, realizes this head as a cosocle product of the one-term enumeration. That product is irreducible by `kpUnlinkedProductIrreducibility` and is its own irreducible head. The predicate `Presents` records the resulting singleton Langlands parameter and the degree equality.

In `realize`, choose a segment at every position. The degree equalities identify the block-size function with the function of segment degrees. Substitution then gives an enumeration of the required total degree with precisely the given factors. To get a unitary central character for each factor, `unitary` specializes square-integrability to a Haar measure on the quotient by the centre. The local splitting data supply the locally compact Hausdorff group topology. The Hilbert-family uniqueness of the reducibility exponent lets us apply `KPCuspidalSegment.not_isWeaklyLinked_of_unitaryHeads` to any pair of factors.

Thus the enumeration is precedence ordered. The metaplectic tensor product and induction witnessing `IsKPInducedProduct` also witness `IsCosocleProduct` after reversing the given isomorphism. The unlinked product theorem proves irreducibility and hence the product is its own Langlands head for this enumeration. The second input supplies the remaining analytic assertion of clause 1.

## Exhaustion and uniqueness

For clause 2 the third input exhibits a summand of an induction which is itself irreducible by the preceding argument. In `split_iso` the retraction implies injectivity. The split inclusion cannot be zero since its source is irreducible and nontrivial. Schur's lemma therefore gives an isomorphism, and the product predicate transports along it.

For clause 3 `compare_products` applies `kpMultisegmentClassification` to the two products. Isomorphism is equivalent to equality of their characters together with weak equivalence of the two multisets of segments. The lemma `compare_segments` rewrites the latter as a bijection of positions pairing weakly equivalent segments. In one direction it reorders the second enumeration and extracts the permutation. In the other direction it uses equality of weak labels at matched positions and invariance of their multiset under permutation.

Finally `compare_same_rank` applies the weak-equivalence clause of the same classification to the two singleton parameters. Equality of singleton multisets of weak labels reduces to equality of the labels. For unequal ranks `compare_factor` uses the fact that weakly equivalent segments have the same degree. Composing the position bijections with those recorded for the factors gives exactly the block permutation, size equalities and transported weak equivalences of the statement.
