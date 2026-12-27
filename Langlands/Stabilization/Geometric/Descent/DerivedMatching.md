# Changing central data on the derived image

Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 16–17, identifies the derived unipotent images by evaluating distributions on tests agreeing near the identity. The local hypothesis here uses agreement near the unipotent set on the derived group, expressed as disjointness of the support of the difference of the restricted tests from `unipotentTranslates` for the trivial torus.

`DerivedMatching` uses one source for both restrictions. It requires that the plain restriction of the fixed distributions give the chosen plain image, and that every test on either side have a counterpart with the same derived germ. The term “plain” refers to the trivial central datum. No inverse to either restriction map is needed.

`DerivedBasis.eval_sameGerm` follows by linearity from the support of each invariant unipotent basis vector, so it holds for the full unipotent distribution space of the derived source. Choose a fixed distribution representing a vector in either image and restrict it to the other test space. Evaluating against a counterpart proves that these operations are inverse, that the forward map is linear, and that it is the unique linear equivalence with this evaluation property. In particular the resulting map `equiv` is independent of the chosen representatives.

`Aligned` is the compatible stable basis choice of p. 17 expressed by equality of ranges of the embeddings of the derived labels after this change of central data. `labels` constructs the bijection on these subsets. `labels_iff` characterizes the bijection by equality of evaluations on all test pairs with the same derived germ. This construction makes no comparison of the global coefficients.
