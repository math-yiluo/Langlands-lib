# Derivatives of height exponentials on a parameter disk

This estimate is derived for the moving compact picture in the generic intertwining comparison of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. The fixed-parameter input is `ParabolicPair.hasModerateGrowth_smoothInductionFrechet`.

For a fixed exponent and unitary inducing representation, `rightWord_growth` applies moderate growth to the seminorm given by the supremum of an iterated right derivative on the maximal compact. Translation by $g^{-1}$ commutes with those derivatives. Evaluation at the identity then bounds the derivative at $g$ by a power of the algebraic scale times a constant depending on the section. The degree is independent of that section.

`ModerateScalar` requires joint continuity, entire dependence on the parameter at fixed group argument and a polynomial bound uniform on the open disk $|z|<2$. `ModerateScalar.height_word` proves these properties for every iterated right derivative of
$$
E_z(g)=\exp(z d(H_P(g))).
$$
At any fixed exponent the corresponding exponential is a spherical section for the trivial representation with the modular shift accounted for, so the fixed estimate applies to all its words. For the empty word at varying $z$, put $u=d(H_P(g))$. The real part of $zu$ is bounded above by $2|\Re u|+2|\Im u|$. Each of the two real exponentials in the resulting product is bounded by the sum of the exponentials with both signs. These four fixed exponents give the required growth bound.

For a nonempty word, first take the derivative for the last letter. Along the one-parameter curve, differentiability of the height pairing follows by a local logarithm of its exponential after subtracting its value at the base point. The chain rule gives
$$
D_X E_z=E_z\, z E_{-1}\, D_X E_1.
$$
Expand the remaining derivatives using `IsSmoothAlong.iteratedRightDerivative_smul`. Every word on the varying exponential is shorter than the original. All other words are on fixed exponentials, with one factor of the parameter. Closure under sums and products completes the induction.
