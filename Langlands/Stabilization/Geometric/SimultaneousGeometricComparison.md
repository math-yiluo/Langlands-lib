# Geometric comparison for a simultaneous coefficient system

The two comparisons concern the solution of the coefficient recursion
of Arthur, *A stable trace formula I*, §7, at the original set of places
of each setting. `RawFamilies.ArchimedeanIntervals.simultaneous` proves
existence and uniqueness of that solution and gives both comparisons
for every solution under the hypotheses below. The construction combines
the argument of *III*, §9, pp. 128–131, with the enlargement and Levi
rearrangement of *I*, §§2 and 10. The use of a common added place at the
archimedean set is explained in `UnipotentIdentityComparison`.

## Building the family

Fix a resolved system \(X\) and raw families \(P\) for its cases.
`ArchimedeanIntervals` uses the set of all infinite places. For the
identity part it specifies toral images, the original expansions and
finiteness of local unipotent indices in the Levi groups. It requires
level products for the cases at this set. For each identity case, at
all but finitely many finite places \(q\), integrality for that case and
its Levi groups must give an interval to the set enlarged by \(q\).

`ArchimedeanIntervals.family` takes this implication itself as the
condition on an allowed place. It chooses an interval only when both
integrality hypotheses hold. Each case can have its own exceptional
set. The Hecke system is supplied by `SimultaneousHeckeTrace` in the
application.

## Using the same traces

For an existing identity family `D`,
`IdentityFamily.HasClasses.simultaneous_of_traces` replaces its Hecke
realization by `X.heckeRealization H R`. All the intervals and lower
families are unchanged. The occurrences of the Hecke realization in
the sources of `HasClasses` supply proofs of the trace properties.
Proof irrelevance therefore lets the same column and extension classes
serve for the new realization.

The proof applies `HasClasses.simultaneous` with the coefficient
recursion, transfer rows, unipotent projection and measure coordinate
results, coefficient range, vanishing, Hecke extraction, return
results, Levi rearrangement, one-place splitting, regular orbit
translation and coefficient induction. `heckeRealization_descent`
supplies both descent laws at the archimedean set. Thus the finite-place
comparison uses the constructed admissible traces. In the archimedean
case the identity family gives the return of the unipotent coefficients
from a good place, followed by descent at the original set. No separation
on archimedean admissible unstable tests is needed.

The last theorem applies this argument to `ArchimedeanIntervals.family`
and takes the unique-existence assertion from `coefficientInduction`.
The elliptic conclusions are equality on admissible extended invariant
indices and, in the quasisplit case, vanishing on admissible extended
endoscopic indices outside the stable subset.

## Hypotheses

The coefficient system must satisfy `Inputs`. The construction uses
`HeckeInputs` at all levels and `FiniteTraceInputs` at those containing
a finite place, with their expansion, local comparison, discrete and
descent hypotheses. The archimedean family requires `HasClasses` for
its sources. The measured return uses `UnipotentRawLiftsStatement`,
`UnipotentRestrictionStatement`, `ConjugacyMeasureStatement`,
`UnipotentInducedMeasureStatement` and `UnipotentInterpolationStatement`
as explicit premises. These concern the raw unipotent lifts, restriction
of labels and tensor rows, comparison of invariant measures, the
induction matrix and interpolation on finite sets of measured orbits.
