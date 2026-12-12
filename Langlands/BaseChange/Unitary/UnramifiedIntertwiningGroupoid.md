# The normalized operators between unitary principal series

For rational Borel and root models, `UnramifiedIntertwiningGroupoid` asserts the existence of operators \(A(w,\chi):I(\chi)\to I(w\chi)\). The target character is a separate argument whose underlying homomorphism equals \(w\chi\). The family is indexed by all unramified characters. Its properties apply only to unitary source characters.

* `HasUniformIntertwiningLimit` requires absolute convergence of the defining integrals on each positive radial deformation for \(s>0\). Division by `R.c` gives a right limit equal to the value of the map on each point of the level. This holds for every representative in the level, every direction strictly positive on the specified coroots, and every section with constant restriction to the level. The integral is over \(U\cap n\bar U n^{-1}\) with its integral points of volume one.
* A standard spherical vector maps to a standard spherical vector.
* The identity acts by the identity. For all Weyl elements \(w,v\) the operators satisfy
  \[
  A(wv,\chi)=A(w,v\chi)\circ A(v,\chi).
  \]

This statement does not require the existence of representatives, directions or flat sections as part of the limit predicate. It expresses the law between different principal series, including arrows outside the stabilizer. This file gives no proof.

## Origin

Keys, *Reducibility of unramified unitary principal series and class-1 representations*, §2, printed p. 398, gives the normalization and composition law. Inverting the group variable exchanges his left action and the right translation model. Casselman, *The unramified principal series of p-adic groups I*, pp. 391 and 397, describes representatives and the spherical coefficient (Theorem 3.1). The statement uses radial limits as a consequence of continuation and gives the formulation for general unramified rational models beyond the simply connected setting of Keys.

* `keys-1982-reducibility-unramified-unitary-principal-series`, SHA-256 `f0d598d7b84295069c7c360c4fcf6142deacb0b53a6f8e8988f54356827fbb26`.
* `casselman-1980-unramified-principal-series-spherical-function`, SHA-256 `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
