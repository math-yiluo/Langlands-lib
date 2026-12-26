# Ordinary Lie algebra matching in coordinates

`OrdinaryKernelStatement` links `LieTrace.OrdinaryMatches` to the
criterion `Generic.KernelMatching` used for testing Fourier transfer
on lattice cosets. This is an internal reduction for AGIKMS,
*Local Intertwining Relations and Co-tempered A-packets of Classical
Groups*, Appendix D.3, pp. 184–185.

Fix a nonarchimedean local field of characteristic zero, an algebraic
closure \(K\), and two affine group schemes \(G,H\) locally of finite
type. Take ordinary data \(D\) with a row locus on the target Lie
algebra, an image relation and a factor \(\Delta\). An index in
`LieTrace.OrdinaryRow K D` comprises a row point \(y\) and rational
orbit representatives \(X,Y\) in its image and in its stable class,
respectively. Both transversals are part of the index. The source
weights are \(\Delta(y,X_j)\), and the target weights are one.

## Inputs

`OrdinaryIntegrals` requires the following facts for kernels \(P,Q\)
with a common additive character and a measured parameter space
\((\Omega,m)\) with row map \(p\).

* The kernels satisfy `Kernel.IsKernel`. Forward and reverse
  transversals exist as in `OrdinaryFinite`. The rows admit cutoffs
  in the sense of `OrbitalRows.AdmitsCutoffs`. Every element of an
  image fibre and of the stable class of a row point is regular.
* The row points of \(p\) vary continuously. An invariant \(c\) is
  continuous at every element of the indicated stable classes and
  constant on each such class. The values \(c(p(w).y)\) induce the
  topology on \(\Omega\).
* Individual target orbital integrals satisfy Howe finiteness on
  bounded families. For regular \(x\), the target kernel
  \(\widehat i_Q(x,\cdot)\) is bounded on each compact set.
* There exist Cartan families for which `WeylRows.Disintegration`
  holds with every system of reverse transversals. This is a change of
  variables on ordinary orbital integrals against regular weights.
* `LieKernel.OrdinaryComparison` holds for \(D,P,Q\) and also for
  identity endoscopy on \(H\) with \(Q,Q\).

Let \(a,b\) give coordinates on the two Lie algebras, with \(a\) a
homeomorphism and \(b\) an additive homeomorphism. The distributions
\(A_i,B_i\) are required to evaluate the ordinary rows on the tests
pulled back by these maps. Pullback must intertwine the specified
operators \(T,U\) with the two Lie Fourier transforms.

## Conclusions

`KernelMatching` holds with scalar \(\gamma_P/\gamma_Q\). In
particular the scalar is nonzero, the rows satisfy `RowBounds`, and
there are common kernel expansions and local tests as in `RowKernel`
and `RowPatches`. Also, for every test pair \(f,g\), the equations
\(A_i(f)=B_i(g)\) for all indices are equivalent to `OrdinaryMatches`
for their pullbacks. The interpretation of \(D\), the analytic inputs
above and the normalization of \(\gamma_P/\gamma_Q\) for a given
endoscopic datum remain separate issues.
