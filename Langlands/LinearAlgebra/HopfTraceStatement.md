# The Hopf trace formula for cochains

`Langlands.LinearAlgebra.HopfTraceStatement` is the alternating trace identity
for an endomorphism of a finite-dimensional cochain complex over a field. In
degree \(q\), the cocycles \(Z^q\) lie in \(C^q\) and the coboundaries \(B^q\)
lie in \(Z^q\). The differential is given as a surjection from \(C^q\) onto
\(B^{q+1}\) with kernel \(Z^q\). The endomorphism preserves cocycles and
coboundaries, and commutes with the differentials. If \(B^0=B^{N+1}=0\), the
alternating sum through degree \(N\) of traces on the \(C^q\) equals that on
the quotients \(H^q=Z^q/B^q\).

This follows from trace additivity for subspaces and quotients. The differential
identifies \(C^q/Z^q\) with \(B^{q+1}\) and identifies their endomorphisms.
In the alternating sum, the contributions of each interior \(B^q\) from
degrees \(q-1\) and \(q\) cancel. Labesse, *Pseudo-coefficients très cuspidaux
et K-théorie*, §7, proof of Proposition 12, printed p. 615, uses the Euler
characteristic of an invariant cochain complex to compute the Lefschetz trace.
