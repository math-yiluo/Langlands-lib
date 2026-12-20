# Height directions on the initial contour

Let the Gram kernel of \(v(y)\) in a complex Hilbert space be a scalar multiple of `DatumGramContour.averagedPairing` on the plane of real part \(u\). Define `heightRaySlope` by \(A(u,y)=\sum_j u_j y_j\). The direction \(y\) satisfies `IsDecayDirection` when \(A(u,y)>0\) and \(A(u\circ\tau,y)\le A(u,y)\) for all target permutations in the pairing.

The estimates follow from the definition of `weylHeightTest`. On the pair of translates \(ty,ry\), its modulus is
\[
  \exp(-t A(u,y))\exp(r A(u\circ\tau,y)).
\]
The imaginary coordinates disappear. Integrating the norm of each coefficient and summing gives a uniform diagonal bound for \(t\ge 0\) and exponential decay for fixed \(r\). Thus `IsDecayDirection.decay` gives `HasDecayingGramRay`. In the presence of a fixed vector pairing against all translates by `heightShiftCharacter` of exponent \(s\), `IsDecayDirection.positive` implies \(A(\operatorname{Re}s,y)>0\).

If every target permutation fixes \(y\), changing both signs in the Gram entry interchanges the arguments by reindexing the second sum in the translation character. The two-ray contradiction `HasDecayingGramRay.not_exponential` therefore excludes any invariant decay direction. In particular the constant vector with value \(\sum_j u_j\) is invariant and has slope \((\sum_j u_j)^2\). This proves `sum_eq_zero_of_exponential`, an unweighted vanishing condition in addition to the rank-weighted centre equation.
