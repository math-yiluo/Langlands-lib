# A norm bound from dyadic moments of a symmetric operator

`SymmetricMomentBoundStatement` bounds \(\lVert Av\rVert\) by \(b\lVert
v\rVert\) for a symmetric operator \(A\) and \(b\geq 0\) when the absolute
diagonal moments \(\lvert\langle v,A^{2^{n+1}}v\rangle\rvert\) are bounded by
\(D b^{2^{n+1}}\) for all \(n\geq 0\). The source is the vectorwise estimate
immediately preceding (11) in the proof of Theorem 1 of Cowling, Haagerup and
Howe, *Almost L² matrix coefficients* (1988), printed p. 101.

Symmetry identifies the moment at \(2^{n+1}\) with
\(\lVert A^{2^n}v\rVert^2\). For \(v\ne 0\), Cauchy–Schwarz bounds this
square by \(\lVert v\rVert\lVert A^{2^{n+1}}v\rVert\). Induction
therefore bounds \((\lVert Av\rVert/\lVert v\rVert)^{2^n}\) by
\(\lVert A^{2^n}v\rVert/\lVert v\rVert\). The moment hypothesis bounds
the corresponding even dyadic powers by a constant times \(b^{2^{n+1}}\).
For \(b>0\), this forces the ratio \(\lVert Av\rVert/(b\lVert v\rVert)\)
to be at most one. For \(b=0\), the second moment gives \(Av=0\).
