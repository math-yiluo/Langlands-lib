# Rational slices in a simultaneous coefficient system

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 12–13, uses the elliptic coefficient of the descendant at the levels
(1.5) in the sum (1.4). The families on which we evaluate this coefficient
are those of *A stable trace formula I. General expansions*, §7, (7.1)–(7.4).
`InvariantTerm.problem` forms the entire coefficient case from the data of
a rational term. `SystemSlice` uses a bounded representative with the
inherited character and requires this case to belong to `X.cases`, for
a fixed `CoefficientSystem.Resolved` solution $X$. This membership includes
the setting, basis and lower families. `elliptic` extracts the support
conditions for the invariant and lower elliptic coefficients from the
support conclusion of that solution.

For a fixed ambient basis label take bounded representatives and these slices
at all rational classes with nonzero quotient weight. Assume that the
ambient levels contain the integral levels almost everywhere. `sum` forms
`InvariantSum.ofBoundedReps` before any raw orbital measure choices.
`term_mem` records membership in the solution for each contributing term.

`completeRows` assumes measured slices at these same representatives with
a common ambient raw function. It uses hyperspeciality outside $S$, the
inclusion of the archimedean places in $S$, triviality of the character on
bounded subgroups outside $S$, the rational component ratio, and the
unipotent boundedness, outside-level, rational ratio, central projection
and class statements. It supplies the elliptic input to `sliceRows` from
`elliptic` and combines the resulting rows by `InvariantSliceRows.completeRows`.
The term at each class stays unchanged by construction. The measured inputs
include the raw formulas of I, (2.4), (2.6) and the descendant level
conditions. This construction leaves their existence as a hypothesis.
