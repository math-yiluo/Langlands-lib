# The local sign class and lattice expressions at infinity

Identify the decomposition quotient with the stabilizer of the chosen infinite place by `arch_range`. Its elements are the identity and at most one complex conjugation. For the local representation on the completion units, `infiniteLocal_cohomology` gives vanishing of first cohomology and the equality of the cardinalities of second cohomology and the stabilizer.

The single-place sign cocycle, transported and read at that coordinate, is a Tate class. By `isTateClass_of_card_le_two` it remains to prove generation and order two for the nontrivial stabilizer. If this cocycle were a differential, evaluation at the identity pair would force the primitive to vanish at the identity. Evaluation at the pair of conjugations would then express $-1$ as a norm. Under the complex embedding the norm is a squared absolute value, which is nonnegative. Thus the class is nonzero and hence generates a group of order two.

Finally `infinite_expression` uses `resolve` with the equivariant reading and insertion maps. Insertion after reading recovers the original factor set since its only possible nonidentity value is the sign idèle at the chosen place.
