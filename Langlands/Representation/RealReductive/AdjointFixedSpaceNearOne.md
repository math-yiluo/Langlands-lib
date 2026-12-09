# The fixed space of a small exponential

`adjointDifference g` is the real-linear endomorphism `Ad(g) − 1` of the underlying vector space of the Lie algebra. Its kernel is `fixedSubalgebra g`.

When `ad X` has complementary kernel and range, `eventually_ker_range_adjointDifference_exp_smul` gives equality of the kernels and of the ranges of `ad X` and `Ad(exp(tX)) − 1` for sufficiently small nonzero real `t`. Conjugation by `exp(tX)` fixes the kernel and preserves the range. On the range, the slope of `Ad(exp(tX)) − 1` tends to the restriction of `ad X`, by the derivative of the operator exponential. That restriction is invertible, so openness of the units makes the slope invertible for sufficiently small nonzero `t`.

The comparison is derived from the adjoint exponential identity and the two notions of regularity in Wallach, *Real Reductive Groups I* (1988), §2.3.1, printed p. 56, for Lie algebra elements, and §2.4.4, printed p. 63, for group elements.
