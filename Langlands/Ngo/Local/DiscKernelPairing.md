# The contribution of the kernel pairing to characteristic coefficients

Let \(A\) be a square matrix over \(O=k[[t]]\) for a field \(k\),
with nullity \(r\) over \(k((t))\). Suppose its reduction has nullity
at least \(r+d\). Assume also that for every \(r\) columns \(V\) in the
integral kernel of \(A\) and every \(r\) columns \(H\) in the integral
kernel of \(A^{\mathsf T}\), the reduction of \(H^{\mathsf T}V\) has
rank at most \(r-c\), expressed as rank plus \(c\) at most \(r\).
Then the coefficient of \(X^r\) in \(\det(XI-A)\) is divisible by
\(t^{c+d}\).

This linear algebra refinement of `DiscCharpolyOrderStatement` is motivated
by the discriminant and conductor in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.7, pp. 46–47. For the adjoint differential the
coefficient at the group rank computes the signed discriminant. Here the
two contributions arise from the special fibre rank defect and the
pairing between left and right kernels over the disc. Relating the latter
to inertia in the adjoint case requires a separate argument.
