# Enveloping induction from the compact Levi

Write \(B=K\cap L\) and \(\mathfrak b\) for its complexified Lie algebra. For a compact Levi pair module \(E\), `LeviInduced.moduleRep` constructs the intermediate pair module
\[
  U(\mathfrak g_{\mathbb C})\otimes_{U(\mathfrak b)} E.
\]
This adapts `CompactEnvelopingInduction` to the subgroup used in the Zuckerman map, for use in resolving the restriction of the compact test. The ambient Lie algebra acts by left multiplication and \(B\) acts diagonally, using the adjoint action on the first factor.

`compactLeviMap` includes \(\mathfrak b\) through the ambient compact algebra. `lift_intermediate_tangent` expresses every intermediate tangent as the image of a compact Levi tangent of the same curve. The tangent lies in the parabolic Lie algebra and projects to the Levi by geometricity. Its real representative already lies in the Levi by `mem_levi_of_real`, so inclusion after projection gives the original vector.

Equivariance of the algebra inclusion and of the coefficient action makes the balancing relations stable. Local finiteness and continuity descend from the tensor product using the compact Levi orbits in the ambient enveloping algebra. To check the tangent formula on a pure tensor, differentiate the two factors by the bilinear orbit rule. If the lifted tangent is \(Z\) with ambient image \(X\), the commutator on the first factor contributes \(Xa-aX\). The derivative on the second factor contributes the action of \(Z\), which balances against \(aX\), leaving precisely left multiplication by \(X\). The adjoint action on generators gives the group and Lie action compatibility. Tensor induction and the quotient map extend the identities to the whole module.
