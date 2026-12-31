# Finite-length pullback in the graded Jacquet construction

`TraceImage.Separation.LiftReduction` takes the seven hypotheses of
`Graded.Reduction` in `GradedJacquetInputs`. These are the normalized
trace formula, finiteness of charts, generation by irreducibles, the
tempered trace statement, twisted density, simultaneous realization of
Jacquet evaluations, and the graded Mackey formula. It asks for the
stronger conclusion `FiniteLifts` in `CuspidalSeparationInputs`.

In this conclusion induction is the transpose of the actual constant
term and pulling a finite-length twisted trace back along a lift leaves
it in the finite-length span on the Levi. The internal reason for the
strengthening is the scope of `Graded.Realization`. Its test works for
all admissible inputs with twisted operators. For finite-length inputs,
the representation-level formulas in `SourceJacquetAction` give the
`Graded.IsJacquetTrace` equations and preserve the intertwining law
and finite length. Thus the same construction can support descent of
virtual finite-length traces even when the individual Jacquet modules
are outside the tempered spectrum.
