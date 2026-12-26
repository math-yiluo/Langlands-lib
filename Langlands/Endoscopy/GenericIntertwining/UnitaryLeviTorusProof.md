# The two diagonal formulas and the inducing scalar

`unitaryLeviTorus` proves `UnitaryLeviTorusStatement`, the unitary general linear calculation for the lift comparison in AGIKMS, Appendix A.6, Lemma A.6.1. It combines four results: `unitaryArtinTransfer` for the reciprocity value at the transfer representatives, `unitaryBlockTorus` for a torus with triangular diagonals on the general linear intervals, `classicalBlockDiagonals` for the diagonal of a conjugate dual, and `unitaryCentralScalar` for the central action on the inducing model.

In the proof choose the parameter of each general linear interval at its first position. The width is positive, and equality of the cut labels identifies the restricted weights throughout the interval. The two parameters obtained this way are denoted by $\phi$ and $Z$ below, with the interval index suppressed. For every lift outside the quadratic subgroup, $Z$ has the class of the dual of the corresponding conjugate of $\phi$.

For a conjugate dual at $u$, first evaluate the conjugated parameter at $u$. Its matrix is the original parameter matrix at the conjugate element. Apply the dual clause of `classicalBlockDiagonals` and compose the indexing equivalences. This gives a triangular diagonal for $Z$ with entries the inverses of those at the conjugate element.

When $x$ is in the subgroup, put $a=x$ and $d=sxs^{-1}$. Use the first clause of `unitaryBlockTorus` on the matrices $\phi(a,1)$ and $\phi(d,1)$. For the negative weight at $a$, the lift $s^{-1}$ sends $a$ to $d$ under the conjugation convention of `QuadraticWeilLift.action`. For the negative weight at $d$, the lift $s$ sends $d$ back to $a$. Inversion of the two diagonals gives precisely the values at the reversed positions.

When $x$ is outside, use the square clause of `unitaryBlockTorus` for $\phi(x^2,1)$. Now the lift $x$ fixes $x^2$ by conjugation. Reversal exchanges the two terms of the difference of axes, inverting the diagonal value. The square formula on initial positions follows from the opposite values of the character on an axis and its reversal.

In both cases the torus retains the prescribed middle values. The transfer result `unitaryArtinTransfer` supplies the reciprocity value at $ad$ or $x^2$ and transports it to the standalone Weil group. In the first case the homomorphism property identifies the product of parameter matrices with the matrix at $ad$. In either case the signed block coordinates supplied by the torus construction now give the action on the inducing representation by `unitaryCentralScalar`.
