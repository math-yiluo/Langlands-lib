# Adding traces through the ordinary flag

`standardComposition` proves `StandardCompositionStatement`. The first
step, `TestFlag.on_space`, compares the Hilbert trace of an integrated
operator with a finite-rank algebraic trace. Suppose the operator maps
into the image of a finite-dimensional space $S$ under an injection $e$,
and intertwines $e$ with $T$. Injectivity puts the range of $T$ in $S$.
`FiniteRankEnd.trace_eq_subspace` and `operatorTrace_eq_trace_of_range`
then compute the two traces on that same $S$.

For each step $W\subseteq V$ of the flag, the action on $W$ can be
written by composing the inclusion, the ambient operator and a linear
left inverse to the inclusion. This exhibits finite rank. Invariance
makes the composite the actual restriction. The inclusion and quotient
map intertwine these restrictions and the action on the simple core.
`FiniteRankEnd.trace_shortExact` adds the two traces, and `on_space`
identifies the quotient trace using the finite-image property of the
core. Induction starts with the zero space. Additivity of the sum on
finitely supported functions accounts for each added quotient, including
another copy of an earlier one.

Finally, map the range of the ambient operator back by a linear left
inverse to the inclusion of the final subspace. The hypothesis on the
range ensures that its image under the inclusion is the entire range.
This gives the $S$ needed to apply `on_space` to the standard operator
itself and finish by the flag calculation.
