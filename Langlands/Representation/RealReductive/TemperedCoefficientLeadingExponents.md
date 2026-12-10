# Real parts of tempered coefficient exponents

`CoefficientExpansion.real_nonpos_of_memLp_gt_two` derives the nonpositive
closed-chamber bound from the coefficient asymptotics. On a noncentral ray,
the strict bound from Casselman–Miličić, Theorem 7.5, holds for all \(p>2\).
Taking \(p\) down to 2 proves the weak bound. On a central ray every restricted
root vanishes, so the half-sum of positive roots vanishes. The closed-chamber
growth criterion with exponential weight one gives the same bound there
because the coefficient is bounded. Subtracting a sum of positive restricted
roots preserves the inequality, extending it to the full exponent support.

The result uses the normalized convention \(e^{(\lambda-\rho)(H)}\). Its
upper bound is the closed-chamber sign condition used for unitary tempered
coefficients in Langlands, *On the classification of irreducible
representations of real algebraic groups* (1973), §4, Lemma 4.10, pp. 75–76
of the UBC typesetting.

`CoefficientExpansion.exists_leadingExponent_strict_off_zero_rays` formalizes
the choice of zero rays and the uniform strict bound used in the same proof.
Among the finitely many leading exponents it chooses one with the largest
number of zeros on a finite family of closed-chamber rays. Any other leading
exponent with those zeros has the same zero set by maximality. The largest
evaluation of these leading exponents on the remaining rays is strictly
negative, so its negative gives a single positive bound. When there are no
such evaluations the bound is vacuous. Every exponent is dominated on the
chamber by a leading exponent. If the exponent vanishes on the selected
rays, its dominating leading exponent also vanishes there, and the same
strict bound applies on the remaining rays. In Langlands's argument the
rays come from the directions dual to the simple restricted roots, and the
strict bound gives the extra decay in the Levi directions in equation (4.14).
