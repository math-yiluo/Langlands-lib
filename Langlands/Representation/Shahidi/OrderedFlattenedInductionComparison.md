# Comparison of ordered and consecutive induction in stages

Let \(F\) be a \(p\)-adic field with supplied topological data. Let \(D\) be a
block shape, let \(S\) refine its blocks, and let \(C_{ij}\) be the smooth
complex inducing representations on the inner blocks. Consider the
normalized outer induction whose \(i\)-th factor is the normalized product
of the \(C_{ij}\). The target is the normalized product of all the
\(C_{ij}\) in consecutive order.

`flattenedInnerInductionEquiv` identifies each inner induction formed by
reading the consecutive family back through the flattening labels with the
original inner induction.
`orderedNestedToFlatWithFactors_eq_flattenProductInduction` identifies the
ordered and consecutive equivalences between these two products. The ordered
equivalence uses the flattening labels and the canonical equality transports
on the inner inductions.
`orderedNestedToFlatWithFactors_heq_flattenProductInduction` gives the same
comparison for shapes and families presented by equality, with the
corresponding labels and canonical inner transports.

The comparison follows from `orderedNestedToFlat_eval` and
`flattenProductInduction_eval`. At a group element, each side evaluates the
outer section there and then the inner sections at the identity. The proof
compares the two maps on the coefficient tensor by applying them to pure
tensors. The transports of each factor agree because flattening a nested
label and then reading it back gives the same label. The equality extends to
all coefficient tensors by multilinearity and to the equivalences by
pointwise equality of sections.
