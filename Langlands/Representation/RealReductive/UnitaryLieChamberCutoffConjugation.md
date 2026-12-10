# Conjugation of the chamber cutoff transform

Write \(C_g X=g^{-1}Xg\) for the action on the product matrix algebra.
The pullback \(F\circ C_g\) is a smooth compactly supported test because
\(C_g\) is a continuous linear equivalence. In the Haar integral at \(X\),
this pullback changes the integrand at \(h\) to \(F(C_{hg}X)\).
The unitary group's Haar measure is right invariant, so the integral and
its angular Vandermonde multiple are unchanged. The two angular families
therefore have the same collision derivative limit in every ordered
chamber. This gives `unitaryLieChamberCollisionDistribution_conj`.

If \(\ell\) is bounded below on the positive cone by \(\varepsilon\) times
the norm, \(\ell\circ C_g\) has the same property with lower bound constant
\(\varepsilon/(1+\|C_{g^{-1}}\|)\). This uses cone preservation by \(C_g\)
and the operator norm bound for its inverse. Applying the same argument
to \(g^{-1}\) gives the equivalence of positivity. In a chamber meeting
the positive angle cone, a compact representative of
\(X\mapsto\phi(\ell(X))\) on the cone pulls back to a representative for
\(\ell\circ C_g\). Distribution invariance then proves
`unitaryLieChamberCutoffTransform_conj`. Outside the positive dual cone
the equality follows from the zero extension.

The continuous linear map `unitaryLieNegativeTraceCovector` sends \(Y\)
to \(X\mapsto-\sum_i\operatorname{Re}\operatorname{tr}(Y_iX_i)\).
Invariance of the trace pairing gives
\(\ell_{C_gY}=\ell_Y\circ C_{g^{-1}}\).
Thus `unitaryLieChamberCutoffTransform_negativeTrace_conj` gives
conjugation invariance as a function of the matrix parameter \(Y\).
