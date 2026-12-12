# Wave operators from a positive resolvent

Let \(S\) be a positive bounded complex-linear operator on a Hilbert space and
let \(b\in\mathbb R\). For each \(s\) in the real spectrum of \(S\), the scalar
kernel of `Langlands.Analysis.ScalarWaveKernel` solves the equation
\(u''=(b-s^{-1})u\) with \(u(0)=1\) and \(u'(0)=0\), using the Lean convention
\(0^{-1}=0\). Multiplication by \(s^2\) gives continuous kernels for the
displacement and its first two time derivatives. The continuous functional
calculus yields the corresponding operator families `displacement`, `velocity`
and `acceleration`.

The time derivatives of these weighted families are taken in operator norm.
The interval fundamental theorem of calculus transfers the scalar derivative
identities to continuous functions on the compact spectrum. The bounded linear
functional calculus then transfers the derivatives to the operators. The
spectral identity \(s\,s^2u''=(bs-1)s^2u\) gives
\(S\,\mathrm{acceleration}=(bS-I)\,\mathrm{displacement}\).

For \(|t|\le T\), the norm of the weighted displacement at a vector \(v\) is
bounded by \(\cosh(T\sqrt b)\|S^2v\|\). The proof squares the pointwise bounds
and applies order preservation of the functional calculus to the corresponding
inner products. If \(S\) has dense range, the bound gives a unique bounded
extension from the range of \(S^2\), called `wave`. A local uniform bound in
time transfers continuity on the dense range to strong continuity on the
Hilbert space. The family is even, has value \(I\) at zero, and commutes with
every bounded complex-linear operator commuting with \(S\). On the range of
\(S^2\) its first two derivatives at \(S^2v\) are the weighted velocity and
acceleration evaluated at \(v\).
