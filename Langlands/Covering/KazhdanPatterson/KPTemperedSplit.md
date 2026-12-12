# The two-block refinement step

`hasUnitQuotient_of_split` assumes one block splits in two, while each other
block retains one child. Suppose the first new block has a central lift of
the uniformizer power with an eigenvalue of absolute value at least one on
the relative Jacquet module. The conclusion is `HasUnitQuotient` on the
flattened shape. By `length_lt_flatten_of_split` this shape is longer.

The first new block need not be the first block overall. Multiply its lift by
a unitary lift on all preceding coarse blocks. The combined projection is a
prefix, hence weakly contracting. The product eigenvalue has unchanged norm.
Apply `unitQuotient_of_weakEigenvalue` from `KPTemperedRefinement`. On any
quotient carrying the product by a unit scalar, divide by the old prefix to
recover a unit action for the first new block. Divide the old whole-block
lift by this one to get the second new block. All other tests are unchanged,
using `unitLift_refined` throughout. The index calculations use the order
on the flattened labels and the two prescribed inner lengths.

This proves the maximality contradiction in the argument for Zou, Lemma 3.19,
conditional on the stated eigenvalue on the relative Jacquet module.
