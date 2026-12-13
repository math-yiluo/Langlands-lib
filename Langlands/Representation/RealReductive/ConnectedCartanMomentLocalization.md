# Localization of a global character pairing to a compact Cartan moment

Let the linear real reductive group $G$ be topologically connected with
$⁰G=G$, and fix a compact Cartan subalgebra $\mathfrak t$. Use Haar measure
$\mu$ on $⁰G$ and probability Haar measure $\tau$ on the compact Cartan.
Given a regular character function $\Theta$ with continuous split character
and a continuous function $f$ on $G$, assume $f\Theta$ is integrable on
$⁰G$ and `HasVanishingNoncompactOrbitalIntegrals` holds for the restriction
of $f$. This last condition asks, for each noncompact $\theta$-stable Cartan,
for a choice of two-sided Cartan Haar measure and compatible quotient measure
with zero orbital integral at almost every regular Cartan element.

`integral_mul_regularCharacter_eq_inv_mul_cartanMoment` gives
$$
\int_{⁰G} f(g)\Theta(g)\,d\mu(g) =
 |W(\mathfrak t)|^{-1}\operatorname{cartanMoment}(f,\Theta).
$$
Here `cartanMoment` uses full conjugation measure, as in `CuspidalCartanMoment`.

The proof adapts the finite partition argument of `CartanWeylPairingLocalization`
to topological connectedness. The fixed algebra of a regular element is a Cartan,
so the regular locus is the union of finitely many sets of regular conjugates
from $\theta$-stable Cartans. Two such sets meeting in a regular element coincide
by conjugacy of its Cartan subgroup. `ae_isRegular_of_connected_fullSlice`
uses the analytic zero-set theorem on the closed image in the units of the
ambient algebra. A regular Cartan exponential witnesses nonvanishing of the
discriminant numerator in the unique connected component.

All compact Cartans give the same set of conjugates. On the other sets,
`setIntegral_mul_regularCharacter_of_abelianCartan` applies by
`commute_of_mem_cartanSubgroup_of_connected`. The regular terms vanish by
hypothesis and the singular ones have zero discriminant. On the compact
piece, use the pushforward of $\tau$ and a compatible quotient measure.
`cartanMoment_eq_quotient` then gives the displayed normalization.

For an inverse diagonal coefficient of a $K$-finite vector in an irreducible
discrete series and the regular character of another irreducible discrete
series, `isEquivalent_of_cartanMoment_ne_zero` deduces equivalence from
nonvanishing of the moment under the same integrability and vanishing
hypotheses. The finite Weyl group has positive order, so the global integral
is nonzero and `isEquivalent_of_discreteSeries_character_integral_ne_zero`
applies. The two representations may have different Hilbert space universes.
