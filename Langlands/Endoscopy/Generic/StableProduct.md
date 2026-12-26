# Stable distributions for a product of Lie algebras

`StableProductStatement` is a derived step in applying Lie transfer
to the two endoscopic factors of AGIKMS, *Local Intertwining Relations
and Co-tempered A-packets of Classical Groups*, Appendix D.3,
pp. 184–185. It addresses the freedom to choose rational orbit
representatives separately in each factor.

Over a nonarchimedean local field \(F\) of characteristic zero, take
an extension \(K/F\), three affine group schemes \(H,L,R\) locally of
finite type and Lie kernels \(Q,A,B\) for a common additive character.
Use the rational points in the orbit over \(K\) for `LieKernel.stable`.
For a point \(y\) and a continuous linear equivalence
\(e:\mathfrak h(F)\to\mathfrak l(F)\times\mathfrak r(F)\),
`ClassProduct` assumes the following conditions.

* Brackets split componentwise. Membership in the stable class of
  \(y\) is equivalent to membership in both corresponding stable
  classes in the factors.
* Two points are rationally conjugate exactly when their projections
  are rationally conjugate in each factor.
* At every point of the stable class, that point and its projections
  are regular and the quotient measures and orbit maps correspond in
  the sense of `ProductQuotient`.

Assume `Q.IsKernel`. Let \(Y,U,V\) be arbitrary rational orbit
transversals in the three stable classes. Let \(D,E\) be distributions
whose values are the sums of \(J_A,J_B\) over \(U,V\), respectively.
Then for every Schwartz–Bruhat test \(\varphi\) on the product,
\[
 (D\otimes E)(\varphi)=\sum_i J_Q(Y_i,\varphi\circ e).
\]
In particular the same right hand side works for every permitted
choice of the two factor transversals.
