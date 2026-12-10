# The translated rank-two Cartan bound at nonnegative split parameter

`HarrisNormOneRankTwoTranslatedCartanBoundStatement` assumes one real place
and a translate with Witt diagonal \((1,-1)\). For a regular tempered
character, its absolute Weyl discriminant weighted norm is bounded by
\(B(1+t)^N\) on this split family for \(t\ge 0\) and angles in
\((-2\pi,2\pi)\).

For \(t>0\), the weights on the two Witt lines are \(1\) and \(-1\), so
the signs satisfy the equal-weight hypothesis of
`harrisNormOneUniformSplitBound`. At \(t=0\), the shared phase on the
Witt lines gives eigenvalues \(e^{i\theta}\) and \(-e^{i\theta}\).
They are distinct for every angular parameter. Thus the entire angle
space is a regular chamber for the translated angular generators.
`harrisNormOneEllipticChamberBound` bounds the weighted character there
on the compact closed angular box. Adding the two constants gives the
stated bound.
