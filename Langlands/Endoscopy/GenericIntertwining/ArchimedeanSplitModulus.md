# The half sum on a split diagonal by Haar scaling

For the archimedean principal series reduction of AGIKMS v3, §2.6, pp. 52–53, the upper triangular exponent must include the modulus shift of §2.7, Proposition 2.7.3, pp. 58–59. This computation derives that shift from the geometry of a single split step.

`SplitRadical` augments `SplitIwasawa` with a homeomorphism $q$ from the field $F$ onto the **whole** nilradical subgroup of the parabolic, given by the image of the upper unipotent. This is the rank-one situation inside the appropriate Levi. The argument applies to either archimedean field.

`add` shows $q(x+y)=q(x)q(y)$. Hence `measure`, the pushforward of the chosen additive Haar measure, is left invariant. It is positive on nonempty open sets by surjectivity and continuity, and finite on compact sets because their preimages are compact. The resulting Haar measure is used in `scalar`.

For the positive diagonal generator $H$, conjugation by $\exp H$ is multiplication by $e^2$ in this chart by `dilate`, using the diagonal action in $\mathrm{SL}_2$. The integral of $f$ after conjugation is therefore
$$
(e^{2})^{-\dim_{\mathbb R} F}\int_N f(n)\,dn.
$$
The parabolic conjugation formula `integral_nilradicalConj_splitPartExp` gives the factor $\exp(-2\rho(H))$ for the same integral. Applying both formulas to the indicator of an open set with positive finite mass and cancelling yields `rho`, namely $\rho(H)=\dim_{\mathbb R} F$.

`SplitRadical.weight` uses this evaluation in `SplitIwasawa.weight`. Its remaining character inputs are the norm-one action and radial formula, the identification of the multiplier with the real dimension, and the inducing exponent evaluated at $H$.
