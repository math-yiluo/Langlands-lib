# Reduced norm of a real Banach algebra exponential

For a multiplicative map \(f\) of real Banach algebras with Fréchet derivative
\(D\) at one, the curve \(g(t)=f(\exp(tX))\) satisfies \(g(s+t)=g(s)g(t)\).
Differentiating at zero and translating gives \(g'(t)=g(t)D(X)\). The
derivative of \(g(t)\exp(-tD(X))\) is zero, so its values at zero and one
agree. This proves \(f(\exp X)=\exp(D(X))\).

`reducedNorm_exp_real` applies this identity to the reduced norm on a scalar
extension presented as a real Banach algebra. The Fréchet derivative in
`ReducedNormCalculus` gives the extended reduced trace. Consequently the
reduced norm of the exponential is the exponential of that trace.
