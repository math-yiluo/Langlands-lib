# Regrouping the proper auxiliary expansions

`leviExtensionSum` proves `LeviExtensionSumStatement`. It implements the use of Lemma 10.2 in the passage to (10.8) on pp. 132–134 of James Arthur, *A stable trace formula I. General expansions*.

First, each pair class has a label on the left. Indeed, take the marked point in each of the two orbits and use the inverse of the label equivalence. The map from the finite set of left labels to pair classes is therefore surjective. Thus the common value on pair classes has finite support, as required by `leviRearrangement`.

Split the sum on left labels into a sum on groups followed by a sum on their proper Levis. The identifications of group weights, prime Weyl ratios and values, together with the smaller expansion, identify it with the weighted sum of gaps. Apply `leviRearrangement` to express the same quantity on the right labels.

For each fixed Levi and datum the support of

$$
 i\longmapsto b(i)\sum_t w_t U_t(i)
$$

lies in the union over extensions $t$ of the supports of $b(i)U_t(i)$. This is a finite union of finite sets. The lemma `sum_finsum_comm` exchanges the finite extension sum with the supported stable sums. After splitting the sum on right labels twice, use this exchange and the three right weight identifications to obtain the asserted expression with $B$. The argument also covers an empty set of extensions.
