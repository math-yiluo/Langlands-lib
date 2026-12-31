# Finite-length pullback for graded lifts

`TraceImage.Separation.liftReduction` proves `LiftReduction`, with all
seven hypotheses of the graded construction.

First `finite_pullback` considers any lift $L$ realizing the Jacquet
trace evaluation up to a fixed scalar $c$. The desired inclusion is a
submodule inequality into the inverse image under the transpose of $L$,
so it suffices to check the generators of `finiteTraces`. Given such a
generator, `sourceJacquetAction` supplies the normalized Levi action on
the radical coinvariants and the operator at the Levi origin. The two
quotient equations identify the resulting distribution $t$ as a Jacquet
trace in the sense of `Graded.IsJacquetTrace`. Admissibility, finite
length and the twisted intertwining equation put $t$ in the generating
set of `finiteTraces` on the Levi. The transfer equation gives the
pullback as $ct$, which belongs to the same span.

Now `Graded.withRealization` constructs induction maps and lifts with
the simultaneous graded formula. It identifies each induction map with
the transpose of the chart's constant term. Substitute these identities
and apply `finite_pullback` to the scaled realization supplied for each
lift. This adds the desired finite-length property while preserving the
same tests and the whole simultaneous formula.
