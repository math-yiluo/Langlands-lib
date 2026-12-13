# Proof of the reduction of discrete elliptic orthogonality

`discreteEllipticOrthogonalityReduction` proves
`DiscreteEllipticOrthogonalityReductionStatement`. The two inputs are
cuspidality of inverse compact-finite discrete series coefficients and
weighted integrability of tempered characters for each Borel structure on
${}^0G$. The argument derives the detection criterion from the elliptic and
Schur pairings of N. R. Wallach, *Real Reductive Groups I* (1988), §§8.6.4,
8.7.3–4 and 1.3.3, printed pp. 322–325 and 23–24.

Let $f$ be the inverse diagonal coefficient at the given nonzero $K$-finite
vector of $\pi$ and let $\Theta$ represent the character of $\sigma$.
Connectedness gives inner type. The first input makes $f$ a full group cusp
form. By `IsFullGroupCuspForm.integral_mul_discreteSeriesCharacter`, the
second input allows the identity

$$
 \int f(g)\Theta(g)\,d\mu(g) = |W|^{-1} M(f,\Theta)
$$

with the Cartan moment of `CuspidalCartanMoment` and probability Haar
measure on the compact Cartan. The Weyl group is finite, so nonvanishing of
the moment implies nonvanishing of the global integral.
`isEquivalent_of_discreteSeries_character_integral_ne_zero` yields
equivalence. Conversely, `IsFullGroupCuspForm.integrable_mul_discreteSeriesCharacter`
provides the integrability required to apply
`discreteSeries_character_integral_ne_zero_of_isEquivalent`. A vanishing
moment would contradict that result by the same identity.
