# Lattice tests for transfer through a common kernel

`KernelCosetsStatement` gives sufficient conditions for the lattice
comparisons used in the passage to Fourier transforms in AGIKMS,
*Local Intertwining Relations and Co-tempered A-packets of Classical
Groups*, Appendix D.3, pp. 184–185. The reduction to lattice tests is
internal. The existence of the common kernel and the geometric and
finiteness hypotheses below remain inputs.

Let \(A_i\) be the distribution of the source orbit row \(X_i\). Write
\(B_i\) for the target distribution and \(T,U\) for the two Fourier
operators with the chosen additive Haar measures and self-dual
bicharacters. `KernelMatching` requires a nonzero scalar \(\gamma\)
and `RowBounds` for the pair \(A,B\). Thus each compact source bound
has a set of relevant rows on which target Howe finiteness holds, with
a clopen target cutoff preserving those rows and killing the others.
It also requires a measured parameter space, a map \(p\) to the row
indices and a locally constant kernel in the parameter variable with
\[
 \gamma A_i(Tf)=\int k_i(w) A_{p(w)}(f)\,dm(w),\qquad
 B_i(Ug)=\int k_i(w) B_{p(w)}(g)\,dm(w).
\]
`RowKernel` includes integrability. `RowPatches` requires local target
tests of nonzero integrated row value with a common compact support
bound for parameters detected from a fixed compact source set.

For \(B_i\) the distribution of \(R_i\), the conclusions are
`CosetVolumes` and `CosetIntegrals`. For \(B_i=R_i\otimes S_i\)
the two target spaces are finite dimensional over one nonarchimedean
local field. Their pairings use the same additive character. The
product uses the direct sum form and the product of the chosen
measures. In this case the target entries are products of the
individual volumes or Gauss integrals on pairs of cosets.

In both cases a source coset has a finite list of target tests
independent of the finite set of rows on which the volume equations
are solved. For a fixed row and any finite lists of source and target
tests, the same finite linear combination of ordinary rows gives
both Fourier evaluations. The factor \(\gamma\) multiplies the
source Gauss integral.
