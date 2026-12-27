# Local interpolation from matching pairs

For a fixed local chart `L` with finite-dimensional real model spaces,
`Local.sourceForm` and `Local.targetForm` collect the raw transfer sums
and stable orbital integrals into linear maps to `L.Row → ℂ`. This
internal construction uses `Transfer.Archimedean.orbitalIntegrals`
for integrability and `ArchIntegrals.restriction` and `integrateForms`
for linearity. The source sum retains the coefficient `rawFactor`.
The rows include all allowed choices of representatives.

The two row vectors agree exactly for matching pairs. The fixed match
in the chart gives compatibility of the measures and existence of a
transversal on each side for every row, independently of the new tests.
The source transversal can be empty. For a row without rational norms
the source sum is zero, so matching forces the stable integral to vanish.

`Local.interpolates_iff_matches` says that two complex linear forms
on the source and auxiliary test spaces admit simultaneous finite
interpolation by regular rows if and only if they agree on every
matching pair. There is no hypothesis of transfer existence for
arbitrary tests. The algebraic argument in `Interpolates.sum_iff`
collects a finite relation between row vectors into a single pair.
Sum the weighted source tests and take the negative sum of the weighted
target tests. Their row vectors agree, so equality of the two forms
gives the required relation on the values. In the converse direction,
interpolation on two samples gives equality whenever their rows agree.

For a model of the transfer on orbital quotients satisfying the
additional `FactorLaw` hypothesis, `Local.Model.existsUnique_iff_matches`
combines this criterion with `Local.Model.interpolates_iff`. Agreement
on matching pairs then characterizes descent to a unique algebraic
linear form on the stable quotient, with the target normalization
specified by `sampleClass`.
