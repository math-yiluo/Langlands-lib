# Character pairings of smooth left-finite coefficients

`RealRepresentation.isLeftCompactFinite_inverseCoefficient` proves that
$g\mapsto d\langle v,P(g^{-1})x\rangle$ is left $K_\infty$-finite for any
$v$ and any $K_\infty$-finite $x$. The linear map from $x$ to this function
intertwines the action of $K_\infty$ with left translation, so the orbit
span of the coefficient is an image of the orbit span of $x$.

`harrisNormOneLeftFiniteCharacterPairing` applies to a continuous left
$K_\infty$-finite function $b$ with the split-centre covariance of the tests
and smooth restriction to $G_1$. Under the stated absolute integrability
hypotheses, its regular character pairing against $\Theta$ is a finite sum
of pairings with diagonal coefficients of $K_\infty$-finite vectors. All
pairings use the same supplied Haar measure on $G_1$.

Multiply $b$ by the explicit cutoffs of `HarrisNormOneLeftInvariantCutoffs`
on the slice, and extend using `TestFunction.ofNormOne`. The covariance of
$b$ identifies each extension with the product of $b$ and the cutoff pulled
back by the split-centre projection. The pullbacks remain left invariant.
`harrisLeftInvariantCutoffImage` gives a common finite-dimensional image in
the compact-finite submodule, and `harrisNormOneCoefficientCutoffPairing`
passes the compressed traces to the integral limit.
