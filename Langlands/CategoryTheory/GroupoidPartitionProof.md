# Proof of additivity over a finite partition

`Langlands.GroupoidCardinality.partition` proves [`PartitionStatement`](GroupoidPartition.md). This is the finite regrouping used in Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), proof of Proposition 8.2.5, p. 146.

The inclusion of each part induces a map of skeletons. The combined map from the disjoint union of the skeletons is surjective, since every representative lies in some part. An equality of images gives an isomorphism of representatives. Closure under isomorphism and uniqueness of the part force their indices to agree. The induced map for this index is injective by full faithfulness.

The resulting bijection gives finiteness of the whole skeleton. For each object use the inclusion of its part to identify its endomorphism type with a finite type. Reindex the defining sum by the bijection and split the sum on the disjoint union. At each term the chosen representatives in the two skeletons are isomorphic in the ambient groupoid. Invariance identifies the weights, and full faithfulness followed by conjugation along the isomorphism identifies the endomorphism types. This gives the same numerator and denominator for both terms.

The proof compares the two divisions term by term without cancelling any order in the field. It therefore works in arbitrary characteristic, even when an automorphism order maps to zero. An empty part contributes an empty sum.
