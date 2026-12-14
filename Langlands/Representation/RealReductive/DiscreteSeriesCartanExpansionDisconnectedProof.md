# The alternating Weyl expansion for disconnected ⁰G

`discreteSeriesCartanExpansionDisconnected` proves part (a) of the elliptic
Cartan character formula in the case of disconnected ⁰G. On the regular
points of the ρ-cover of the given Cartan subgroup, the product of the Weyl
denominator and the regular character is a scalar multiple of the Weyl
alternant of one genuine character. The proof uses
`DiscreteSeriesCartanExpansionStatement.disconnected` to specialize an
argument valid for either component structure of ⁰G.

## Recovering a parameter on the derived group

Apply `discreteSeriesCartanExpansion_of_cartanMoments` with
`compactCentreDerivedProduct` on the identity component of ⁰G. The remaining
inputs concern a connected semisimple group with finite centre, a compact
Cartan 𝔱 and a Haar measure ν. Existence of 𝔱 makes the norm-one group the
whole group. After identifying the given measurable structure with the
Borel structure, `fullSliceRegularParameterExistence_of_fundamentalSeries`
applies `compactCartanFundamentalSeries` and `blattnerCartanTrace` to realize
each regular parameter at ν.

To see why these realizations suffice, take a nonzero K-finite vector in
an irreducible discrete series. Its diagonal coefficient evaluated at the
inverse is cuspidal by `discreteCoefficientCuspidality` and is nonzero at
the identity. `cuspidalRegularMomentReduction` supplies a nonzero regular
Cartan moment. Its identity limit follows from smooth extension and orbital
evaluation on the compact Cartan. The alternative requiring vanishing in
the absence of compact Cartans is vacuous because 𝔱 is given.

The character of the realization for this parameter gives the same moment
by equality of the compact Cartan formulas. `discreteEllipticOrthogonality`
then identifies the two representations up to equivalence. Transport of
the trace across this equivalence supplies the parameter for the original
representation.

## Passing to all components

For discrete series the compact central product transfers this exhaustion
to the identity component of ⁰G. Apply its character formula to one
irreducible constituent of the restriction. The projection trace formula
compares the sum of its conjugate characters with the ambient character.
The central action extends the Cartan formula, and averaging over Weyl
cosets gives the single alternant on the full cover.

For nondegenerate limits `NondegenerateLimitCartanExpansion` obtains the
local trace formulas on the summands of the restriction by compression.
The scalar commutant gives the trace comparison for one summand, so the
same finite-index averaging applies. Neither case requires a bound on
split rank.
