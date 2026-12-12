# Trace volume of deep order levels in the special unitary kernel

`localKernelOrderCongruencePoints` cuts out the order congruence inside a local
norm-multiplier kernel. For an order lattice and a sufficiently small nonzero
scalar \(a\), `exists_measure_localKernelOrderCongruencePoints` identifies its
trace Haar mass with the additive trace volume of the intersection of
\(a\Lambda_v\) with the special unitary Lie algebra.

The proof uses `exists_localOrderExponentialVolume` to identify the ambient
order congruence by the exponential. The order Lie lattice eventually lies
inside the fixed trace chart by compactness of the completed order.
The kernel criterion cuts out the special unitary Lie subspace in that chart,
and `comap_eq_normSimilitudeKernelHaarInChart` evaluates Haar measure there.
