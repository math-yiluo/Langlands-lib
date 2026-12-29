# Continuous Galois classes of the cup cocycles

The comparison of splitting factors in the descent argument of Mœglin–Waldspurger I.6.3 (13), p. 164, leads to a comparison of cup cocycles. This module gives the elementary cohomological step for locally constant factor sets on the Galois group of an algebraic extension \(L/K\). The target of `WeylCup.galoisClass` is `BrauerComparison.continuousUnitCohomology K L 2`, with the Krull topology on the automorphism group and discrete coefficients \(L^\times\).

For an inhomogeneous factor set \(a\), `unitTwo` uses the homogeneous formula
\[
 (x,y,z)\longmapsto x\cdot a(x^{-1}y,y^{-1}z).
\]
Joint continuity of the unit action and local constancy give the continuous map. Cancelling simultaneous translations proves invariance. Applying \(x\) to the multiplicative cocycle identity at three successive differences gives the four-term homogeneous identity. In the complex of topological modules the scalar map sending one to this cochain factors through cycles. Evaluating the lift at one and projecting to homology gives the class.

`LocallySplit.galoisClass_eq` uses a locally constant primitive \(v\) for \(a/b\). The differential of `unitOne`, given by \((x,y)\mapsto x\cdot v(x^{-1}y)\), is the difference of the two homogeneous cochains in additive notation. Injectivity of the inclusion of cycles identifies this difference with the image of the primitive in cycles, which the homology projection kills. Taking \(b=1\) gives `LocallySplit.galoisClass_zero`. These lemmas require the primitive on the Galois group itself. A splitting only on a dense subgroup would need an extension argument.
