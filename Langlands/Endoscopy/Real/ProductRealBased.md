# The ordinary torus character in the angular trace

The proof of Kaletha–Mezo, Lemma 5.2.2 (arXiv:2605.06922v1, p. 34),
gives the chamber-based embedding term on the complex subgroup as
$(z/\bar z)^\rho$, with the half sum of positive coroots on the dual side.
Here the frame has the type C or D coordinates of `Frame.rho`. The corresponding
entry `rhoIndex j` is $j+(N_O\bmod 2)$ with indices starting at zero.

`basedWeight` models the restriction to the circle. For an ordinary character
$\chi$ on the product of circles, take its value at $z^2$ in coordinate $j$
and multiply by $z^{2\rho_j}$. The square comes from $z/\bar z$ on the circle.
`basedTrace` adds each entry and its inverse, with a middle one in odd dimension.
This is a coordinate calculation. It does not construct the full L-embedding
or prove that a given torus parameter corresponds to $\chi$.

`torusBase e` is the continuous character with exponents $e_j-\rho_j$.
The embedding term restores the exponents $2e_j$ on the circle. Conversely,
if `basedTrace χ` equals any `circleTrace f`, linear independence of distinct
multiplicative characters forces each entry to be one of the even powers
in the latter trace. Indeed, its multiplicity on the left is positive even
if some entries coincide. Cancelling the embedding term and using surjectivity
of squaring on the circle determines the restriction to each coordinate axis.
Every torus element is a product of such axis elements, so this determines the
character. `torusBase_injective` gives uniqueness for a fixed character.

`basedTrace_iff` applies the calculation to `AngularFactors` of a discrete
sum. Precisely the `torusBase e` with `SignedSpectrum x e` have the required
trace. The argument needs no continuity hypothesis on the input homomorphism.
