# The complete chamber after refinement

The type A induction in stages in AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3, needs the positive system of the complete flag at each adjacent block. `ParabolicPair.refinement` chooses a regular element by its signs. This module compares the actual chambers without imposing a particular size on the perturbation in that construction.

A matrix centralizing the refined split component commutes with both grading elements. The outer blocks and inner labels distinguish every pair of coordinates between them. Thus this centralizer is diagonal. It follows from the defining centralizer property of the refined split part and minimality of the complete flag that their split parts coincide. `refineLift` uses the identity representative between the two pairs and acts as the identity on the underlying matrices.

For each difference of diagonal entries, `outer_weight` and `inner_weight` evaluate the transported weight at the separate grading elements. Positivity in the refinement is lexicographic in those two values by `pos_regularElement_refinement_iff`. At adjacent indices this is exactly the comparison of the original indices by `merged_lt`. Since every restricted root is an entry difference for the full linear group with the star involution, `refineLift_positive` establishes agreement on all roots.
