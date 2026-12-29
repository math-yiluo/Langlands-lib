# Global induction with common geometric data

The induction in Arthur, *A stable trace formula III*, §1, (1.4)–(1.5),
allows the use of smaller global cases in the descent step for
Lemma 2.1. The comparison at one set of places can involve other
levels of the same group. Accordingly the induction here works on all
levels of all groups through a bound on `GlobalKGroup.inductionRank`.

## Inputs

`InductiveData` refers to a single solution of the coefficient
recursion. The central actions, raw coefficients with their levels,
and regular identity intervals at the archimedean set are fixed.
The following two inputs are supplied separately for each case under
`Descent.InductionHypothesis`. This hypothesis gives elliptic
comparison for quotient presentations in the original system of
strictly smaller derived dimension or on the quasisplit inner form in
the equal-dimensional step.

* `RationalCaseInputs` includes the noncentral comparison for the
  quotient, lifting of central parts and preservation of bounded
  parts by the auxiliary transfers. It also specifies the character,
  normalization, basis and matching conditions.
* At a set containing a finite place, `FiniteExpansions` supplies the
  invariant coefficient expansion and support conditions, the trace
  and its geometric expansions, the local weighted conclusions and
  the discrete data. Local induction (1.2)–(1.3) enters through the
  local results used in those inputs.

The row hypothesis `GlobalRows` concerns the family actually selected
at each bound. For each original identity case it requires, cofinitely
in the added place, compatible positions, blocks, columns, centre
orders and ordinary and stable row comparisons when the level and
direct auxiliary levels are ready. The argument retains this
hypothesis. It does not infer it from existence of intervals.

## Proof

`shifts` uses `rationalCaseInputs` on the bounded system with the
restriction of the common central actions. `expansion` restricts the
finite-place inputs, including membership of each proper Levi.
`family` uses the resulting Hecke realization and the restriction of
the regular identity intervals.

`bounded` converts global rows to extension classes by
`classes_of_globalRows`, applies `simultaneous_of_shifts`, and
specializes to the restricted solution. `simultaneous` invokes
`comparison_by_rank` to discharge all the smaller-group comparisons
and uses uniqueness from `coefficientInduction` to pass to any
solution.

The supporting statements for raw lifts, restriction, conjugacy
measure, induced measure and interpolation are explicit parameters.
These have their small-universe specializations throughout. The
conclusion gives the unipotent and elliptic comparisons at every
setting of the given coefficient system.
