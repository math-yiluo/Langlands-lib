# Height transport by twisted normalizers

`LeviHeightActionStatement` states the geometric identification used with `leviDatum`. Let $M\to P\to G$ be an `InducingParabolic` presentation. `IsGeometricTwist` requires the automorphism $\theta$ of $G(\mathbb A)$ to come from an $F$-isomorphism of $G$ with itself and to have finite order on the real split centre $A_G$. The identity twist is included.

The statement compares properness of the rational Levi image with the condition $\mathfrak a_G\ne\mathfrak a_M$ in `LeviDatum.IsProper`. For each rational $u=d\theta$ normalizing $M(F)$, it asserts that transport of heights determines a unique linear map preserving the central heights and that `LeviHeight.action` is bijective. Thus the choice of the identity in the absence of uniqueness in `LeviHeight.action` is immaterial under these hypotheses.

Write $B$ for that action on $V=\mathfrak a_M$, $W$ for `centralHeights` and $Z$ for `twistedCentralHeights`. The last space is defined from points of $M(\mathbb A)$ mapping to $\theta$-fixed elements of $A_G$. The statement requires $Z=W\cap\ker(B-1)$ and the equivalence
\[
 (\forall x\in V,\ Bx-x\in Z\ \Longrightarrow\ x\in Z)
 \quad\Longleftrightarrow\quad
 \det(B-1\mid V/W)\ne 0.
\]

## Source and mathematical origin

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1205 (`moeglin-waldspurger-2016-twisted-stabilization-2`), impose regularity on the parameter quotient by the twisted central directions, then use the weight $|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}$ on the smaller quotient. The height formulation uses the equivalent absence of a nonzero fixed vector in the real quotient. Dualization and inversion preserve the absence of eigenvalue one. For the geometric identification one needs the rational normalizer to transport the algebraic Levi and its rational characters, and the split-component heights to span the dual character space. Finite order on $W$ makes the induced difference invertible on $W/Z$. The determinant factorization `quotientDet_ne_zero_iff` in `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight` explains the equivalence. The separate inverse absolute determinant on $W/Z$ occurs in the central normalization on p. 1206. This module states the geometric result and does not prove it.
