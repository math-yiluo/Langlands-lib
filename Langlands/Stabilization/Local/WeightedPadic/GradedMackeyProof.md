# Leading terms of the normalized twisted Jacquet trace

`TraceImage.Graded.mackey` proves `Mackey` from `GradedJacquetInputs`.
Let \(D\) be the inducing chart and \(C\) the chart for the Jacquet functor.
Assume the Levi of \(D\) has dimension at most that of \(C\).

## Counting the terms

`Cells.reduction` counts the double cosets in \(P_D\backslash M(F)/P_C\)
fixed by \(x\mapsto z_D\alpha(x)z_C^{-1}\) that admit a representative
with a transport. Such a representative identifies the two Levi groups by
conjugation and matches their twisted origins up to translation by an element
\(a\) of the Levi of \(D\). This finite count \(r\) depends only on the charts.
The identity gives a leading coset when \(C=D\). Strict inequality of the
dimensions rules out a Levi isomorphism and hence gives \(r=0\).

For a series and a torus parameter, the reduction uses the imaginary twist of
the inducing representation and its compact model. `Cells.expansion` computes
the trace on normalized radical coinvariants as a sum over fixed cosets.
The twisting operator permutes the pieces in each longer cycle, whose trace
therefore vanishes. On a fixed coset without transport, `Cells.properOrbit`
gives zero or induction of a covariant distribution from a strictly smaller
source. Their sum belongs to `lower C.N`.

## Reinducing a leading term

Write \(\pi,A\) for the twisted inducing data at the chosen parameter.
For a leading representative \(x\) with Levi isomorphism \(f\) on points,
`Cells.fullOrbit` identifies the summand with the twisted trace of
\(\pi\circ f\) with operator \(\omega(x)\pi(a)A\).
The reduction proves temperedness by transport. To compare its induction
through \(C\) with the induction through \(D\), one needs equality on every
ambient test function.

`Cells.transportConstantTerm` compares the regular orbital integrals of the
two normalized constant terms after transferring the first by \(m\mapsto f(m)a\)
and including the Haar measure ratio and the factor \(\omega(x)\).
`Cells.parabolicConjugationReduction` applies twisted density to their
difference against the covariant inducing trace. Here `twistedDensity_of_singular`
supplies density from `twistedSingularOrbital`.

Thus each of the \(r\) tempered summands induces to the original inducing
trace. Indexing these summands by `Fin r` and subtracting their sum leaves
precisely the contribution in `lower C.N`.
