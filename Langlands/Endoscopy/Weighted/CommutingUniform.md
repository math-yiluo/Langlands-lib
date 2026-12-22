# Uniform exclusion of normalized commuting pairs

Let \(G\) be smooth, affine and connected over a valued field \(F\).
Suppose \(x\) has full centralizer a maximal torus. Fix finite Lie
coordinates \(c\) and a representation \(\rho\) with injective differential
over \(\overline F\). Write \(\chi_\tau\) for the characteristic polynomial
of the differential of a representation \(\tau\).

`uniform_excludesPair` supplies \(a\in F^\times\), \(|a|\le 1\), such that
over every valued extension \(K/F\) in the same universe the following
configuration is impossible.

* The coordinates of \(y,z\) are integral, and some coordinate of \(z\)
  is one.
* All coordinates of \(v,w\) have absolute value strictly less than \(|a|\).
* The vectors satisfy
  \[
  [y,z]=0,\qquad \chi_{\mathrm{Ad}}(y)=\chi_{\mathrm{Ad}}(x_K+v),
  \qquad \chi_\rho(z)=\chi_\rho(w).
  \]

This is the obstruction needed when a conjugated difference is normalized
by a coordinate of largest absolute value. The proof adds the coordinates
of \(v,w\) to `pairPolynomials`, forming `pairSystem`. Over an algebraic
closure any common zero must have \(v=w=0\). By compatibility of scalar
extension with the bracket and adjoint differential, `commuting_semisimple`
from `CommutingToral` then makes \(z\) semisimple. The characteristic
polynomial at zero and Cayley–Hamilton give nilpotence of \(d\rho(z)\).
Semisimplicity and injectivity give \(z=0\), contradicting normalization.

The estimate `uniform_nullstellensatz` now applies to `pairSystem`.
Evaluating the four blocks of variables at \(y,z,v,w\) makes the original
equations vanish exactly, while the two extra blocks are bounded strictly
by \(|a|\). This contradicts the estimate.
