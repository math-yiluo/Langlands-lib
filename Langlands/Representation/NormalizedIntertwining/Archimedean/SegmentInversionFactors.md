# Inversion factors on the reversed segment parameter

The reversed segment parameter is the list of inducing exponents obtained
by reversing the order within each segment of Mœglin and Waldspurger's
diagram in §I.11, pp. 640–641. Condition (b) says that the permutation
\(\sigma\) is increasing within each segment. Thus an inversion of
\(\sigma\) compares two distinct segments, and reversal keeps both
indices in their original segments. Their difference is the difference
of two center coordinates plus a constant. This affine map is surjective.

`exists_hyperplaneProduct_factor_of_segment_inversions` assumes a
nonzero entire function of one variable for each inversion. After
composition with the corresponding affine maps the factors are each
nonzero on an open dense set. Their finite product is therefore nonzero
somewhere. `exists_hyperplaneProduct_factor_of_finset_prod` extracts the
list of hyperplane forms through the chosen point, counting orders of
vanishing, and leaves an entire factor nonzero at that point. This is a
scalar result about a supplied product denominator.
