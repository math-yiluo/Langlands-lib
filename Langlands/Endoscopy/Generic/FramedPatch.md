# Orbit patches with prescribed centralizer coordinates

`FramedPatchStatement` relates the small orbit test of `OrbitPatch` to the
stabilizer volumes in `OrbitTerm.FrameMass`. This is a local measure
calculation for the comparison of orbital integrals and generic coefficients
in AGIKMS, Theorem D.1.2 and Appendix D.3.

Take the matrix exponential setting of `ExponentialVolumesStatement`, with
nilpotent point \(x\), commutator \(d\), compact open additive subgroup
\(L\subset Y\), and bi-invariant group Haar measure \(\mu\). Suppose the
orbit map has a local section continuous at \(x\) and taking \(x\) to one.
Let \(R\) be a quotient orbital distribution for \(x\) and \(\mu\).
Assume that for compact open \(U\) in a neighborhood of zero,
\(\mu(e(U))=dY(U)\), where \(dY\) is an additive Haar measure.

Choose an injective continuous linear map \(C:E\to Y\) from a finite
dimensional normed space onto \(\ker d\), any additive Haar measure \(db\)
there, and any complex weight \(w\). Write \(M=C^{-1}(L)\). Then
\[
 q=\frac{dY(L)}{db(M)}\ne 0 .
\]
There is an orbit term \(T\) at \(x\) with weight \(w\) whose unweighted
integral is a positive multiple of \(R\) and is quotient orbital for
\(\mu\). For a stabilizer Haar measure compatible with \(\mu\) and the
quotient measure of \(T\), the mass of \(e(C(S))\) in the stabilizer is
\(q\,db(S)\) for all sufficiently small compact open \(S\subset E\).

The same integral satisfies `OrbitPatch` in dimension
\(\dim_F\operatorname{im}d\), with radii `dilationRadius` of \(t_n\) and
cells \(x+t_nB\), for every contraction \(t_n\in F^\times\) and every
compact open additive subgroup \(B\) satisfying
\(d^{-1}(sB)=sL+\ker d\) for all \(s\in F^\times\).
