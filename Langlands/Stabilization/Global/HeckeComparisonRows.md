# Constructing the comparison on a finite set of places

Arthur, *The Endoscopic Classification of Representations*, §3.5,
pp. 158–161, uses the local standard character expansions, separation on
one Levi and products of local tests in the passage to (3.5.8) and (3.5.9).
`HeckeComparisonRowsStatement` is a derived construction of the inputs
for `HeckeLocalizationStatement` at a given set of places.

Fix an admissible Hecke system, elliptic data, target symmetries, a
positive expansion on the resulting family and a localization `K` of it.
For each place fix a predicate `central` on the occurrences in its rows.
`Marked` pairs a row system and such a predicate. `Rows.FromStandards`
requires a composition series description such that for each inverse
transition there is a descent whose rows and triviality predicate agree
with the marked pair for every proof of the leading coefficient property.
This formulation retains the identification of the trivial classes when
transporting the local character formula.

`RowModels` assumes the following data.

* Global orbital rows are given by block evaluations, and the twist
  preserves the outside subgroup. The tensor model specifies compact
  coordinates, normalized product bases, central units and the vanishing
  of the relevant fixed spaces off the active spectrum.
* Stable evaluations commute with restriction. For each source test,
  place and active datum there is a local target matching the test both
  before and after passage to the product rows.
* Each marked pair comes from standards as above. Each reference orbit
  has a cuspidal chart with bounded representatives and separating
  multipliers on the twist parameters.

Assume `ComparisonRowLemmas`, which collects the results on block and
orbital products, tensor traces, inverse transition, local characters and
cuspidal separation together with their indicated prerequisites. Suppose
also that the source level equals the system level, the selected finite
places contain the initial ones, and `K.U` contains every datum active
there. Then there is a `K.Comparison` with orbital and spectral product
formulas, local presentations satisfying the character formula and finite
class condition, and separation at each place. An occurrence is marked
exactly when the corresponding orbit in this comparison is trivial.

The statement leaves the realization of `RowModels` for a particular
family and the identification of supplementary occurrences as separate
questions.
