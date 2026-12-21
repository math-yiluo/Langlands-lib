# Coordinates for a self-dual weight filtration

`Langlands.Endoscopy.Tempered.GradedAxesStatement` applies
`IsotropicChainStatement` to the positive part of an integer grading.
The full filtration is recovered by orthogonality. This supplies
coordinates for the contracting diagonal elements used in the local
expansion argument for AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, Appendix D.4, pp. 188–189.

Let `C` be `IsotropicFlagCoordinates` for a group \(G\) acting on
\(F^N\) with \(r\) outer pairs and nondegenerate form \(B\). Assume
the middle subspace is anisotropic and a subgroup \(K\) satisfies
`C.ReducesLines K`. Suppose the integer-indexed subspaces \(W_i\) are
independent, span \(F^N\), and satisfy \(B(W_i,W_j)=0\) for \(i+j\ne0\).
Write
\[
  P_a=\sum_{i\ge a} W_i
\]
for `gradeAtLeast W a`.

There exist \(k\in K\) and integer coordinate weights \(d_j\) such that
\(d_{N-1-j}=-d_j\), the middle weights are zero, and for all \(a\)
and \(x\)
\[
   x\in P_a \quad\Longleftrightarrow\quad
   (k x)_j=0\ \text{whenever }d_j<a.
\]
In particular the group element works simultaneously for all steps
of the filtration. No assertion about moving the individual summands
\(W_i\) to coordinate subspaces is needed.
