# Smoothness from compact right derivatives

For normed real vector space valued functions on the covered maximal
compact subgroup, smoothness in the lifted charts is equivalent to the
existence and continuity of every iterated compact right derivative.

For a smooth parametrization \(\psi\), the map
`coverCompactRightCoordinateDifferential` differentiates
\(y \mapsto e(\psi(x)^{-1}\psi(y))\) at \(y=x\), where \(e\) is the
chart centered at the identity. This differential is smooth in \(x\)
because the two-variable expression is smooth near the diagonal.
The inverse-chart identity expresses \(\psi(y)\) near \(\psi(x)\)
by the translated exponential at \(\psi(x)\). Composing the
Fréchet derivative in that exponential with the coordinate
differential gives a derivative in the parametrization. Induction
on the order of differentiability uses this formula for the whole
family of right word derivatives. Taking the parametrizations to be
the translated exponentials gives manifold smoothness.

For the converse, a compact right derivative in the direction \(X\)
is the partial derivative at \(t=0\) of
\((k,t) \mapsto u(k\widetilde{\exp}(tX))\). In each translated
exponential chart this is a partial derivative of a smooth map, so
it is smooth. Iteration gives the continuous derivative family.
