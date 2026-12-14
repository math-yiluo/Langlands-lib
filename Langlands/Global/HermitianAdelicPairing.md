# The adelic trace pairing of Hermitian triples

For the Hermitian form $h$ with diagonal coefficient $a$ and a hyperbolic plane, `adelicFramePairing` applies the split adelic character to the regular trace of $h(x,y)+h(y,x)$. The function `adelicFramePhase` applies the same character to the trace of $t h(x,x)$ for a symmetric rational unit $t$. These functions use real and finite scalar extensions of the rational algebra.

Additivity of the character and the trace identities of `HermitianTracePhase` give the bicharacter laws, polarization by right multiplication by $t$, and inversion of the phase when the frequency changes to $-t^{-1}$ and $x$ changes to $xt$. Both evaluations on rational inputs are trivial by the extension formulas of `HermitianFrameLattice` and triviality of the adelic character on the diagonal.

For a finite-dimensional simple rational algebra with $a$ a unit, `adelicFramePairing_separating` detects every nonzero rational triple. Choose a rational partner with nonzero polar trace $r$, multiply it by $1/(2r)$, and extend only at the real place. The character is then the exponential of $1/2$ in $\mathbb R/\mathbb Z$, which is nontrivial.
