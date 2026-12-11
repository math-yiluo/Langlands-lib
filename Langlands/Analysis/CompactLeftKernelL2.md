# Square-integrable inputs to compact left kernel operators

`compactLeftKernelIntegral` is the continuous-function-valued Bochner integral
of inverse left translations against a scalar weight and a parametrizing
measure. The lemma `exists_compactLeftKernelL2` extends this operator from
continuous functions to square-integrable functions on a compact group. It
assumes that the continuous weight is essentially bounded
and that the parametrization pushes its finite measure forward to a measure
dominated by a finite multiple of the compact group measure. The group measure
is finite, weakly regular and invariant under inversion and right translation.

At each evaluation point, the norm of the integral is bounded by the bound on
the weight times the integral of the input norm against the pushed-forward
measure. Measure domination and invariance give a uniform bound in terms of
the input's \(L^1\) norm. Hölder's inequality bounds this by its \(L^2\) norm
times the square root of the group measure's total mass. Density of continuous
functions in \(L^2\) then extends the average continuously to \(L^2\), with
values in the Banach space of continuous functions.
