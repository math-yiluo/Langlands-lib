# Ordinary regular orbital integrals of Harris pseudo-coefficients

The theorem `harrisRegularPseudoCoefficientOrdinaryOrbital` proves
`HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement` from
`HarrisRegularPseudoCoefficientModelReduction`.
Suppose that a centrally covariant test function has the signed delta trace
on the tempered representations with the inverse central character.
The discrete series selected by this trace has a regular character $\Theta$
representing its operator trace on $G_1=\{|\nu|=1\}$. For every regular
semisimple $\gamma$ and every choice of the compatible measures $O$, the
ordinary orbital integral vanishes off the elliptic locus. On that locus it is
$$
\frac{s\,\Theta(\gamma^{-1})}{\operatorname{vol}_{O}(G_{1,\gamma})},
$$
where $s$ is the sign in the trace and the denominator is the total mass of
the supplied Haar measure on the slice centralizer. The absolute value in
$|\nu|=1$ retains the negative multiplier component when it exists.

## Proof

We apply `harrisRegularPseudoCoefficientOrdinaryOrbitalFromInputs` in
`HarrisNormOneDiscreteSeriesCoefficientReduction`. Its first input comes
from `harishChandraRegularCharacter` in `HarishChandraRegularCharacterProof`
via `harrisNormOneRegularCharacterReduction`. This gives the regular
character with the `HasTrace` identity on the norm-one group.

The reduction constructs a normalized inverse matrix coefficient $b$.
`harrisNormOneCoefficientTemperedIntegrability` makes its tempered
character pairings well defined. Discrete-series orthogonality and
`harrisNormOneCoefficientNonDiscreteVanishing` give the unsigned delta
pairing. The two geometric inputs are
`harrisNormOneCoefficientNonEllipticVanishing` and
`harrisNormOneCoefficientEllipticConvergence`. The latter supplies the
estimates for `harrisNormOneEllipticCharacterComparison`, which evaluates
the elliptic orbital integral of $b$ on the slice.

For the sixth input we specialize `discreteSeriesCoefficientOrbitalDensityRankOne`
from `DiscreteSeriesCoefficientOrbitalDensityRankOneProof` to `harrisSimilitude D C`.
The bridge `harrisNormOneCoefficientOrbitalVanishing_of_density` applies
the split-rank bound for this group and transports orbital vanishing to
the Harris slice. Then `harrisNormOneCoefficientDensity_of_orbitalVanishing`
puts each regular orbital integral in the pointwise closure of the span of
tempered character pairings on the family of tests enlarged by $b$.

In `HarrisRegularPseudoCoefficientOrdinaryOrbitalReduction`, evaluation at
the given test minus $s$ times evaluation at $b$ is continuous for pointwise
convergence. Trace uniqueness and the two delta identities make this
functional zero on the generating pairings, hence also on the orbital
integral. This transfers the formula for $b$ to the test with the factor
$s$. Central covariance then accounts for the scaling in `orbitalTest`
and converts the inverse normalized argument to $\gamma^{-1}$.
