# Occurrence on a compact Cartan in split rank at most one

The argument applies `discreteSeriesCartanOccurrenceRankOneReduction` to the
ambient group using representations on the identity component of its norm-one
group. For regular parameters,
`discreteSeriesCartanOccurrenceRankOne` applies
`fullSliceRegularParameterExistence_of_fundamentalSeries` directly to the
identity component. The input is `compactCartanFundamentalSeries`.
The theorem `blattnerCartanTrace` recovers the character formula on the
component from the Blattner spectrum. The construction uses the
integral double of a regular parameter to prove strictness of the
coinvariant inequalities for the original parameter.

For singular parameters, `hasBlattnerModels_of_fundamentalSeries` provides
models at regular parameters. The same trace theorem and
`hasStrictRegularSeeds_of_blattnerModels` realize them with the lowest compact
type and strict coinvariant inequalities. Translation from the regular
parameter shifted by twice the half sum of positive roots gives a unitary
limit by `nondegenerateLimitExistenceRankOne_of_strictRegularSeeds`.
The reduction uses `limitOfDiscreteSeriesCompactCartanCharacterRankOne` on
the identity component. `harishChandraRegularCharacter` supplies local limit characters
and regular characters of ambient constituents. The finite-index induction
argument gives a nonzero coefficient of the prescribed genuine character.

See Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 12.26
and Corollary 12.27, printed pp. 460–461, for the limit construction, §X.5, printed
pp. 355–356, for character regularity, and §XII.8, printed pp. 470–471, for the
passage through the components.
