# Traces after splitting the centre of the cover

`IsCoverSectionProduct` expresses a sufficient condition for the cover
trace argument. A smooth test is a scalar multiple of the convolution of
two smooth tests, and the right factor has zero translated radical
integrals for every standard parabolic and every system of radical lifts.
This condition comes from combining the product criterion for trace class
with the vanishing required to detect the cuspidal subspace.

`isCoverSectionProduct_of_tensor` verifies the condition from the local
convolution presentation in `kpTraceSupercuspTensor` and smoothness of the
tensor factors. Unimodularity passes through the finite covering projection.
The restricted tensor convolution then gives the global product up to a
scalar, and the distinguished finite factor gives the required vanishing.

For a family satisfying the condition, `coverSectionTrace` gives
`HasCoverSectionTrace` for its normalized split averages. The automorphic
quotient carries a finite nonzero right invariant measure. The split group
carries the specified right invariant Haar measure. The common multiplier
on the full integral operators is the inverse normalizing scalar times the
Haar factor comparing the transported product measure with cover Haar
measure. In particular it is independent of the local test and the power.

The proof applies the trace class criterion to the span of products for a
single choice of radical lifts. Vanishing for the section itself follows by
convolving on the left. Integration in split coordinates identifies the
scaled operator with that of the normalized average. Finally the quotient
intertwiner transports this operator to a left quotient with a quotient
measure, preserving trace class and trace under unitary conjugation.
