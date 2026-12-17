# Linear cuspidal moments for determinant split tests

This internal specialization of `restrictedSectionMoments` concerns
$\mathrm{GL}_{r+1}$ over a number field. A section assigns to an index and a
local Schwartz–Bruhat function at a fixed finite place an adelic function
in matrix coordinates. `HasLinearSectionTests` requires each selected
function to give an adelic test on the group scheme points with vanishing
constant terms on all two-sided slices at some finite place. The place of
vanishing may depend on the test.

`linearSectionTrace` uses the determinant splitting and
`kpTraceLinearSlices.splitOperator` to get trace class and cuspidal image
on the canonical ambient space. The scalar relating the integral there to
the normalized split test is `kpTraceLinearSplitScale`. The unitary
identification `kpTraceLinearUnitary.trace` then gives the trace on the
rational quotient of the determinant norm-one group.

`linearSectionMoments` assumes the section translation formula, the
adelic products with a common level on the selected family, and the scaled
power law for every archimedean Haar measure with smooth initial function.
The factors at power index $i$ use the archimedean index $2i+1$. The
conclusion gives operator moments for the normalized split tests with
coefficients indexed by `KPLinearIndex`. Each coefficient is a scalar
multiple of a local irreducible admissible distribution character.

The proof transfers unimodularity to the two factors and applies
`linearLevelSmoothing` and `linearSectionTrace`. The canonical cuspidal
space is the Hilbert sum of the closures of the realizations with trivial
split centre. `linearSectionModel` uses the chosen finite-place model in
the completion coordinates of `kpTraceCompletion` and the separation
property of its occurrences in each closure. These are the remaining
inputs to the restricted moment theorem.
