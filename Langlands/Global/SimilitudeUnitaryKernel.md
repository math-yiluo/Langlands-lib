# The norm-multiplier kernel as a restriction of scalars

Let \(k \subset F \subset E\) be a tower of finite field extensions with
\(E/F\) separable quadratic. Let \(B\) be central simple over \(E\) with an
involution that restricts to the quadratic conjugation on \(E\).
`restrictedNormMultiplierKernelIso` identifies the kernel of the reduced norm
and multiplier homomorphism over \(k\) with
\(\operatorname{Res}_{F/k}\operatorname{SU}(B,\tau)\), where \(\tau\) denotes
the involution viewed over \(F\).

On a test scheme over \(k\) with section algebra \(R\), the kernel points are
special unitary points with coefficients in \(F\otimes_k R\), by
`restrictedNormMultiplierKernelPointsEquiv`. The special unitary scheme is of
finite type because its defining equations give a closed immersion into the
finite algebra's unit group. Its Weil restriction evaluates on the spectrum of
\(F\otimes_k R\), whose section algebra is canonically \(F\otimes_k R\).

For naturality, the underlying unit of a kernel point is the image of the
original similitude under the tensor associativity isomorphism. This
isomorphism commutes with coefficient maps. The comparison between an affine
test algebra and its sections also commutes with coefficient maps, so the two
point descriptions give a natural multiplicative equivalence on all tests.
The representing group schemes are therefore isomorphic.
