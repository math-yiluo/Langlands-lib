# Regular discrete series from the fundamental series on the original group

`RealReductiveGroup.hasBlattnerModels_of_fundamentalSeries` derives algebraic
Blattner models on a compact Cartan of a connected group from
`CompactCartanFundamentalSeriesStatement`. The latter includes unitarity of
upward translations, as in Wallach, *Real Reductive Groups I* (1988),
§§6.7.6 and 6.8.1, pp. 200–202. The argument adapts `BlattnerStrictness`
and `JacquetWeightTranslationProof` to the shifted lattice. In particular,
it needs no integrality hypothesis on the half sum of positive roots.

## Doubling and the chamber

Write $\Delta$ for the positive roots determined by a regular Harish-Chandra
parameter $\lambda$. The set `RealReductiveGroup.regularIntegralChamber`
consists of the regular analytically integral forms with positive roots
$\Delta$. It records precisely the three properties needed to use an integral
parameter in the chamber and translation estimates.
The shift lemma gives integrality of $\lambda-\rho$,
and $2\rho$ is the sum of the positive roots. Thus
$2\lambda=2(\lambda-\rho)+2\rho$ is integral. Doubling preserves regularity
and the positive system since it doubles every root pairing. This yields
`add_self_mem_regularIntegralChamber`. The fundamental series hypothesis applies to $\lambda$
by dominance and integrality of the lowest compact weight. It supplies all
properties of the model except the strict coinvariant inequalities. The proof
transfers the resulting model to the requested carrier universe by finite
generation and `GKModule.IsEquivalent.isBlattnerModel`.

## The strict inequality

Take a minimal parabolic $P$, a coinvariant eigenfunctional with weight
$\eta$, and a nonzero $a$ in the closed positive chamber. The finite-dimensional
quotient from Osborne's theorem allows `exists_parameter` to realize the
eigenvalue at $a$ on a Cartan containing the split direction. Matching
infinitesimal characters identifies the transported parameter with $\lambda$.
The coroot sign inequalities of `JacquetTranslationCompact` at $2\lambda$
give the same strict signs at $\lambda$ by division by two.

`exists_direction` gives $T$ in the compact Cartan with
$\operatorname{Im}\alpha(T)<0$ for some root $\alpha$. Applying its evaluation
identity to $2\lambda$ and dividing by two gives
$$
\operatorname{Re}\eta(a)=\rho_P(a)+\operatorname{Im}\lambda(T).
$$
For every integral dominant weight $\beta$, we prove
$\operatorname{Im}\beta(T)\ge 0$. Otherwise, taking $\mu=n\beta$ for a sufficiently
large natural number gives
$$
\rho_P(a)+\operatorname{Im}(\lambda+\mu)(T)<0.
$$

Choose the finite-dimensional factor at $\mu$ from the fundamental series
hypothesis. Use `compact_weights` at $2\lambda$ only for a weight basis and
maximality of the grade at $\mu$. Apply `isolated_shift` with the signs at
$\lambda$ to see that only $\mu$ selects the desired translated central
character. The Cartan identification transports these data to the opposite
chamber, where `GKModule.exists_jacquetWeight_aligned` gives a nonzero Jacquet
eigenfunctional on the translation at $\lambda+\mu$. Its eigenvalue has the
negative real part displayed above, contradicting the nonnegative bound
`GKModule.jacquet_re_nonneg_of_coinvariant_bound` from `unitaryCoinvariantBound`
for the unitarizable translation.

If $\operatorname{Im}\lambda(T)\le 0$, `exists_dominant_translation` applied
to $2\lambda$ and the root $\alpha$ above gives a dominant integral shift
with negative imaginary part on $T$, contradicting the bound just proved.
This proves the strict inequality.

`HasDominantJacquetDirections` records the stronger conclusion for each
Cartan weight functional annihilating the positive root spaces in the
specified chamber. The same identification takes the regular parameter
to its normalized weight, preserves parameter characters, transports finite
weight bases in the fundamental series universe, and gives nonnegativity
on all dominant integral forms and strict positivity on the parameter.
`exists_blattnerModel_with_dominantJacquetDirections` retains this data
on the original module before changing the carrier universe.

## Passage to discrete series

`RealReductiveGroup.fullSliceRegularParameterExistence_of_fundamentalSeries`
assumes in addition `BlattnerCartanTraceStatement` on the given group. On a
connected group with full norm-one subgroup it applies
`IsBlattnerModel.exists_discreteSeriesOfParameter` to the model above.
`coefficientAsymptotics` supplies the strict coinvariant criterion for square
integrability, and `harishChandraRegularCharacter` supplies the regular
character to which the assumed trace formula applies. This proves regular
parameter existence on the full slice, with the specified Haar measure.
