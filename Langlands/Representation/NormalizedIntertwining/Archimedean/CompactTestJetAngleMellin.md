# The real rank-one Mellin numerator in finite test jets

Let \(F(\theta,y)\) be jointly smooth, with every slice in \(y\)
supported in a fixed compact set \(K\). The finite jet of
\(F(\theta,\cdot)\) through order \(q\) is a smooth function of \(\theta\)
with values in the Banach space `compactTestJetSpace K q`.
`compactTestJetAngleNumerator` applies `angleNumerator` to this family.

For a holomorphic parameter \(u\), the numerator is holomorphic in the
jet norm where \(\operatorname{Re}u>-(N+1)\). On
\(\operatorname{Re}u>0\), suppose the scalar kernel satisfies the
cotangent amplitude identity `HasCotangentAmplitude` at each \(y\).
Inverting cotangent on \((0,\pi)\) gives a jet-valued kernel with the same
identity. The cotangent substitution proves integrability and identifies
the jet-valued numerator with the integral multiplied by
`denominator (N + 1) u`. Continuous linear evaluation at \(y\) recovers the
scalar kernel and commutes with the integral.
