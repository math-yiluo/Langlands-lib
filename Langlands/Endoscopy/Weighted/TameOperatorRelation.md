# Correspondence of absolute Galois elements over two tame frames

This internal comparison uses the tame operator attached to each absolute Galois element in `TameQuotientProof`. Its purpose is to move locally constant data between absolute Galois groups without a choice of continuous lifts.

The operator is uniquely characterized by `RealizedBy`. Every operator has an absolute realizer, by `WeightImage.exists_realizer`. On multiplying two realizers the residue actions compose and the first residue action acts on the second system of root ratios before multiplication. `TransportGeneration.realizedBy_mul` and uniqueness give compatibility of the correspondence with group multiplication.

The set of pairs with equal operators is closed in the product of the two absolute Galois groups. Equality of the residue actions is closed by continuity and the Hausdorff property. For each tame index the root ratio depends only on the image of one algebraic element, whose stabilizer is open. Equality of the corresponding residues is therefore locally constant. Intersect these closed conditions over all indices.

Suppose that two functions agree on this correspondence and that the first function is locally constant. For each value, intersect the correspondence with the inverse image of the complement of its first fiber. The projection of this closed set to the second group is closed by compactness of the first group. Surjectivity on operators identifies the projection with the complement of the second fiber. Thus every fiber of the second function is open.
