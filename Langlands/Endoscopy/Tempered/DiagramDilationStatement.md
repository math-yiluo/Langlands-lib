# Square dilation of the geometric support

`Langlands.Endoscopy.Tempered.DiagramDilationStatement` isolates the
geometric part of the homogeneity calculation for ordinary Lie algebra
transfer in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Appendix D.3–D.4.

Work over a nonarchimedean local field \(F\) with a separable closure
\(K\). Let \(C\) be a `LieTrace.OrdinaryContext` for \(G,S,H\), where
the diagrams go through \(S\), and let \(D\) be ordinary kernel data
satisfying `LieTrace.OrdinaryGeometry C D`.
For every \(a\in F^\times\), the statement gives

\[
  a^2 y\in D.\mathrm{rows}\iff y\in D.\mathrm{rows},\qquad
  D.\mathrm{image}(a^2y,a^2x)\iff D.\mathrm{image}(y,x).
\]

Consequently `KernelRows.Homogeneous D` is equivalent to the identity

\[
  \frac{\Delta_D(a^2y,a^2x)}{\Delta_D(y,x)}=1
\]

for \(y\) on the geometric row locus and \(x\) admitting a diagram
with \(y\). The support condition makes the denominator nonzero on
these pairs. Here \(\Delta_D\) is the residual transfer factor, with
the absolute discriminant treated separately. The identity on this
support is a remaining condition in the equivalence.
