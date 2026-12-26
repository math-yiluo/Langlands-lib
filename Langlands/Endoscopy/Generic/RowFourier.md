# Transfer through a common Fourier kernel

`RowFourierStatement` is a sufficient criterion for the two kinds of
matching used in AGIKMS, *Local Intertwining Relations and Co-tempered
A-packets of Classical Groups*, Appendix D.3, pp. 184–185. It is a
derived result about distributions. The regular parameter space and
the requisite kernel identities must be supplied separately in any
endoscopic application.

Let \(A_i,B_i\) be families of distributions on two additive groups
with Schwartz–Bruhat Fourier operators \(T,U\). The index set \(I\) can
be infinite. Let \(p:\Omega\to I\) parametrize rows and let \(m\) be
a measure on \(\Omega\). `RowKernel` requires locally constant
functions \(k_i\) in the parameter variable such that
\[
 \gamma A_i(Tf)=\int_\Omega k_i(w) A_{p(w)}(f)\,dm(w),\qquad
 B_i(Ug)=\int_\Omega k_i(w) B_{p(w)}(g)\,dm(w).
\]
Both integrands must be integrable for every test. The same kernel and
measure occur in both formulas. The scalar \(\gamma\) must be nonzero.

Two further conditions control the image of the target distributions.

* `RowPatches` starts with a compact support bound \(K\) on the source.
  There is one compact target bound \(L\). If \(A_{p(w)}\) detects any
  test supported in \(K\), then in every neighborhood of \(w\) there
  is a function \(v\mapsto B_{p(v)}(g)\) vanishing outside that
  neighborhood and having nonzero integral, for some \(g\) supported in
  \(L\).
* `RowBounds` encloses all rows detecting a test supported in a given
  compact set in a family on which the target satisfies
  `LieTrace.HoweFinite`. Multiplication by the indicator of a single
  clopen set must preserve the target distributions on that family and
  annihilate all the others.

Then for every \(f\) there exists one \(g\) with \(A_i(f)=B_i(g)\) for
all \(i\). Also, on any two finite lists of tests, a single finite
linear combination of the pairs \((A_j,B_j)\) agrees with
\((\gamma A_i\circ T,B_i\circ U)\). In particular any matching pair
remains matching after applying \(\gamma T\) and \(U\). The finite
interpolation formulation allows direct use on lattice indicators.
