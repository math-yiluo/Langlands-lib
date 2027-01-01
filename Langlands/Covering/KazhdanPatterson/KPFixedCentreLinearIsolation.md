# Isolation of the linear cuspidal closure by local occurrences

Let $S$ be a cuspidal operator realization of rank $r+1$ over a number
field with compact adele quotient, trivial on the split centre. Let $P$
be an irreducible closed invariant subspace of the canonical automorphic
$L^2$ of the same general linear group. Choose bicontinuous field
identifications $e_v$ from the finite completions to the completions
for the adic absolute values.

`HasKPLinearOccurrence` asks for one irreducible admissible ordinary
representation at $v$ in the latter coordinates. Transported by $e_v$,
it must be a component of $S$ in the sense of
`IsCuspidalRealizationLocalComponent` and admit a nonzero linear
intertwiner into the canonical local action with range in $P$.
The condition on $P$ only asserts occurrence. It requires no density
of images in $P$.

`eq_cuspidalClosure_of_kpLinearOccurrence` proves that if this holds
at all but finitely many finite places, then
$P=\mathrm{cuspidalRealizationClosure}(S)$. This equality concerns
actual subspaces. Cuspidality of $P$ is a consequence of the identification
with the cuspidal closure and is not a hypothesis.

## Proof

This is a form of `generalLinearDiscreteCuspidalHeckeIsolation` adapted
to the local components used for character lifts. Choose a restricted
trace factorization for $P$ by `nonempty_generalLinearRestrictedTraceSummand`
and use `kpLinearFactors` for the closure of $S$. In the chart
`kpLinearCompletionChart` the local representation is smooth and
irreducible. The component condition identifies it with the local factor
of the closure by `kpLinearFactors_equiv`. The intertwiner gives the
corresponding identification for $P$ by the local isotypy clause of the
factorization. Composing gives `HasKPLinearOccurrence.equiv`.

Exclude the two finite sets of bad places of the factorizations and
the finite exceptional set for occurrence. Each remaining local factor
has a line of integral fixed vectors. The equivalence carries one line
to the other and intertwines the corner algebra actions. Evaluating on a
nonzero fixed vector gives equality of the corner characters, hence of
the spherical characters in the common matrix chart. Finally take a
spectral presentation from an irreducible admissible finite slice of
$S$ and its canonical completion from the unitary form on a determinant
band. With these data `eq_cuspidalRealizationClosure_of_same_sphericalCharacters`
applies discrete Hecke isolation to give the equality.
