# Central and special unitary exponential coordinates on the real slice

`realSliceExp` sends a skew vector to its exponential with multiplier one.
The same map on the central and special unitary subspaces gives `realCentralExp`
and `realSpecialUnitarySliceExp`. A central vector commutes with every real
algebra element, so the exponential of its sum with a special unitary vector
is the product of their exponentials.

`realSliceExponentialBox_prod` applies this identity to an exponential box in
the basis obtained by concatenating bases of the central and special unitary
subspaces. The two sets of coordinate inequalities give the two factors.
The central exponential has the same norm-multiplier value under a Hermitian
twist because its underlying unit and multiplier are the same in both groups.
The special unitary factors lie in the corresponding kernels by the
membership criteria in `SimilitudeRealSpecialUnitaryChart`.

The central norm-multiplier coordinates are injective near zero. If two
coordinates have the same image, the exponential of their difference lies
in the kernel. On a sufficiently small ball the special unitary chart then
puts the difference in the special unitary Lie subspace, where its central
component must vanish.
