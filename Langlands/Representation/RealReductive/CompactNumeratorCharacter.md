# Reflection and dominant coefficients for the compact character

N. R. Wallach, *Real Reductive Groups I* (1988), §2.5.2, pp. 65–66, and
§§2.5.3–4, pp. 66–67, uses the compact half sum and the highest weight for
the compact Weyl character formula. Here the compact group is the maximal
compact subgroup and the finite formal sum uses the **unshifted** denominator.

For reflection invariance, a nonzero differential weight space has an
analytically integral, hence imaginary, weight. The compact Weyl normalizer
contains a representative acting on this form by the specified reflection.
Equivariance of the differential gives an injection of weight spaces via
the representation of this representative. Involutivity gives equality of
dimensions. Zero spaces pose no problem in the inequality.

To compute the coefficient at a dominant integral weight $ν$, pair with
$ν+ρ_C$. This functional is strictly positive on all compact positive roots.
At a maximum over the character support, the denominator leaves the weight
multiplicity unchanged and each positive root operator acts by zero. The same
conclusion holds above the maximum with zero multiplicity. Otherwise, a
higher maximizing weight contributes a nonzero numerator coefficient. The
strict norm comparison in `compactNumerator_norm_lt` and the Casimir identity
`compactNumerator_norm_eq` force the numerator coefficient at $ν$ to vanish.
The highest space there is zero as well. Indeed, any nonzero highest vector
would generate the irreducible module. Ordered PBW in
`cyclicLieSubmodule_eq_span_negativeWords` reduces its span to words in
negative root vectors. Induction on these words bounds their weights by
$ν$ for this functional, so all coordinates at higher weights vanish.

Finally `compactNumerator_trace` evaluates each monomial at $X$ by the
exponential of its weight on $X$. This is a ring homomorphism, and the
weight basis diagonalizes the action of $\exp X$. Thus evaluation of the
product gives the trace times the denominator at every $X$.
