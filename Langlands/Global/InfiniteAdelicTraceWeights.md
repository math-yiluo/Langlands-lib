# Weights for the sum of real parts

Each infinite place contributes one real part to the real adelic matrix
trace pairing. In the complexified coefficient algebra a real completion
has one factor and a complex completion has two. `traceWeight` gives
the first factor weight one and each of the conjugate pair weight one
half. `traceWeight_nonneg` uses the partial order on the complex numbers.

`sum_re_eq_sum_traceWeight` rewrites the sum of the real parts of the
components of an infinite adele as a sum of its complex evaluations with
these weights. This is derived from `complexifiedScalarCoordinates_tmul`
and the mixed-space description of `InfiniteAdeleRing`. To compare the
real parts in the completion and in its canonical embedding, apply the
norm-square identity for `z + 1` on both sides of the isometry. Splitting
the finite sum into real and complex places then reduces the formula to
the real embedding identity and the average of `z` and its conjugate.
