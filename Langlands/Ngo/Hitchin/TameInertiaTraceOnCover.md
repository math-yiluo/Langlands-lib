# Reduction and trace on an affine test of the cover

Let \(Z\to S\) be finite, with a finite group \(G\) acting on \(Z\) over
\(S\). For an affine test \(T\to S\), the scheme \(Y=T\times_S Z\) is
affine. The geometric input to the tame norm argument concerns the ring
\(B=\Gamma(Y,\mathcal O_Y)\).

* `square_on_cover` treats the reduction of \(T=\operatorname{Spec}D\)
  by a square-zero ideal \(I\). The square of rings of global sections is
  a pushout. The quotient \(B/IB\) receives compatible maps from \(B\)
  and \(D/I\), so the projection to \(B/IB\) factors through restriction
  to the reduced test along \(D\to D/I\). Its restriction kernel is
  therefore contained in \(IB\), whose square vanishes.
* `coverAction` uses pullback of functions by the inverse group element.
  The action is natural in \(T\), so a section restricting to one still
  restricts to one after translating it.
* `trace_on_cover` assumes that \(n\) is invertible on \(S\) and every
  geometric point stabilizer on \(Z\) has exponent dividing \(n\).
  A geometric point of \(\operatorname{Spec} B\) fixed by the ring action
  of \(g\) yields via the affine isomorphism a geometric point of \(Y\),
  and hence one of \(Z\), fixed by \(g^{-1}\). The exponent condition
  follows for \(g\) as well. Now `trace_one` applies to \(B\).
