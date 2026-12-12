# Smooth pullbacks on the test domain in \(L^2\)

`RealReductiveGroup.smoothTestPullback` pulls compactly supported smooth
functions back along a smooth homeomorphism with smooth inverse.
`l2Pullback` acts by the same composition on \(L^2\) classes if both
directions preserve the measure. The norm is preserved by change of
variables, and composing the two pullbacks gives the identity.
`smoothTestToL2_smoothTestPullback` identifies these actions on test
functions.

The left regular action pulls back along \(x\mapsto g^{-1}x\), and the
right regular action pulls back along \(x\mapsto xg\). Left and right
invariance of the measure make the respective actions unitary on
\(L^2\). The left action on tests commutes with invariant differentiation
because \(g^{-1}(x\exp(sY))=(g^{-1}x)\exp(sY)\).
