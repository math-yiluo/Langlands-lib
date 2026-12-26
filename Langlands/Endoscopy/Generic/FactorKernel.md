# Ordinary Fourier matching with two target factors

`FactorKernelStatement` combines the ordinary Lie comparison with
product coordinates on the endoscopic target. This is a derived
criterion for the Fourier transfer in AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix
D.3, pp. 184–185.

Over a nonarchimedean local field of characteristic zero with algebraic
closure \(K\), take affine group schemes \(G,H,L,R\) locally of finite
type, with Lie kernels \(P,Q,A,B\) for a common additive character
\(\psi\). Assume `OrdinaryIntegrals` for \(P,Q\), the ordinary datum
\(D\), a measured space of parameters with row map, and an invariant.
In particular this includes the pointwise ordinary and identity kernel
comparisons and the Cartan integration hypotheses of `OrdinaryKernel`.
Let \(e\) give continuous linear coordinates from the Lie algebra of
\(H\) to the product of those of \(L,R\). It must carry the pairing
of \(Q\) to the orthogonal sum \(\beta\) of the pairings of \(A,B\),
and `ClassProduct` must hold at the point of every ordinary row.

A surjection \(q:I\to\texttt{OrdinaryRow}\ K\ D\) assigns an ordinary
row to each index. At \(i\), choose transversals in the two stable
classes of the coordinates of the point of \(q(i)\). Let \(X_i\)
be the source distribution of \(q(i)\) and \(Y_i,Z_i\) the stable
sums of the factor orbital integrals on these transversals. Put
\(C_i=Y_i\otimes Z_i\).

The conclusions are as follows.

* The image of the self-dual measure of \(Q\) under \(e\) is the
  product of those of \(A,B\). The quotient \(\gamma_P/\gamma_Q\)
  equals `fourierTransferFactor` for the source pairing and \(\beta\).
* For every pair of tests \(f,g\), the equalities \(X_i(f)=C_i(g)\)
  at all indices are equivalent to ordinary Lie matching of \(f\)
  with \(g\circ e\).
* The form \(\beta\) is symmetric and nondegenerate. `KernelMatching`
  holds for \(X,C\), the Lie transform `P.hat`, the Fourier transform
  of \(\beta\) for any additive Haar measure equal to the stated
  product, and the indicated transfer factor.

Identification of the transfer factor with the reciprocal of a
Whittaker-normalized weight requires a separate sign calculation.
