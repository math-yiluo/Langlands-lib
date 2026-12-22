# Cocycle classes of a product of compact circles

`Cartan.TorusCocycle s` describes a continuous real Weil cocycle in the dual torus with the inversion action on all coordinates. A simultaneous conjugator is a single tuple of complex units. Choosing a conjugator on every axis gives precisely such a tuple, so the criterion `CircleCocycle.cohomologous_iff` applies coordinate by coordinate.

`TorusCocycle.correspondence` identifies the quotient by this relation with the continuous characters of `Torus s`. The forward map takes a product of the characters descended through $z/\bar z$ in `ProductRealTorusCocycle`. Evaluating it on an axis leaves just that character. The inverse restricts to the axes and takes the normalized circle cocycles. The proof uses the factorization of a torus element as the product of its axis elements. This works also for the empty product.

## The chamber correction

The proof of Kaletha–Mezo, arXiv:2605.06922v1, Lemma 5.2.2, p. 34, gives the correction $(z/\bar z)^\rho$ on the complex subgroup. With the integral coordinates in `ProductRealBased`, `corrected` multiplies the original coordinate by the normalized circle cocycle of exponent $\rho_i$. In particular the correcting cocycle takes value one at the chosen Weil lift. For `ofWeights e`, the descended character has exponents $e_i-\rho_i$, and `corrected_ofWeights` gives the exact value $(z/\bar z)^{e_i}$ after correction.

`standardTrace` sums the corrected coordinates and their inverses on the complex subgroup, including one extra trivial weight in odd dimension. On the unit circle the ratio is the square, so `standardTrace_circle` recovers `basedTrace`. For a discrete real sum and `AngularFactors` with orthogonal factor $\beta$, `standardTrace_iff` applies `basedTrace_iff` and the classification by characters. Agreement on the circle with the matrix trace of $\beta$ is equivalent to conjugacy of the cocycle to `ofWeights e` for a signed placement of the spectrum.

This calculation concerns the standard trace. It does not specify a Tits lift in the ambient dual group or identify signed placements with a single real Weyl orbit.
