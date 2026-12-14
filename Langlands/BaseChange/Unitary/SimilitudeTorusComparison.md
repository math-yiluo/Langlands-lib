# Comparison by characters along a quotient of a torus

Let $N$ be a continuous surjective homomorphism from a finite product of circles to a compact Hausdorff abelian group. Use Haar measure $\mu$ on the source and $N_*\mu$ on the target. For continuous complex functions $u$ on the source and $v$ on the target, `eq_mul_pullback_of_character_integrals` proves $u=c(v\circ N)$ under two conditions.

* For each target character $\zeta$, the coefficient of $u$ against $\overline{\zeta\circ N}$ equals $c$ times that of $v$ against $\overline\zeta$.
* The coefficients of $u$ for characters that do not descend vanish.

The first condition gives the desired comparison by measure transport. For the second, translation by an element of the kernel shows the coefficient of the pullback also vanishes, using `integral_starCharacter_pullback_eq_zero` from `SimilitudeScalarTestPair`.

This is a consequence of Fourier uniqueness on a torus. `inverseTorusCharacter` packages the inverse of an integer monomial as a continuous circle character. Its conjugate has the positive exponent used by `torusFourierCoeff`, so the difference has zero coefficients in the convention of `eq_zero_of_torusFourierCoeff_eq_zero`.
