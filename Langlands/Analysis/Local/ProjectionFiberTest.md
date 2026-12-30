# A constant fiber mass test for simultaneous Weil formulas

`OpenProjection.sameKernel_of_fiberTest` is a criterion for
`OpenProjection.SameKernel` from `QuotientKernelCancellation`. It applies
the integral test in `FiberAverageTest` to an inverse-image subgroup.
Write \(p:C\to G\) for the open projection, \(H\subset G\) for the
subgroup, \(L=p^{-1}H\), and \(i:K\to C\) for a continuous homomorphism
with \(pi=1\).

Assume the ambient integral formula with averages over \(K\). For
measurable sets \(s\subset C\), \(t\subset G\), `FiberTest` requires
\(t\cap H\subset p(C)\) and
\[
  \mu_K\{k:i(k)x\in s\}=b\,1_t(p(x)) \qquad(x\in L).
\]
For a family of such tests along a nontrivial filter, assume that the
ratio of the real values of \(b\,\mu_H(t\cap H)\) and
\(\mu_L(s\cap L)\) tends to one. The subgroup measures and the measure
of \(K\) are s-finite. The source subgroup measure is bi-invariant, the
target subgroup measure is left invariant and invariant under inversion,
and the measure on \(K\) is invariant under inversion. The two ambient
groups have second countable topology and all three groups carry their
Borel structures.

Push \(\mu_K\) forward to the kernel by \(k\mapsto i(k)\). Change of
variables for this pushforward gives the first Weil formula. Restrict the
two homomorphisms to \(K\to L\to H\). Since \(L\) is the full inverse
image, a point of \(H\) outside the image of \(L\) lies outside \(p(C)\).
The restrictions of each test pair \(1_s,b\,1_t\) thus satisfy
`FiberAverage`, and the assumed ratio is exactly the ratio of their
integrals. Apply `FiberAverage.integral_eq_of_tendsto` to the given
measurable integrand and its average on \(H\), obtaining the second Weil
formula with the same pushed-forward measure.
