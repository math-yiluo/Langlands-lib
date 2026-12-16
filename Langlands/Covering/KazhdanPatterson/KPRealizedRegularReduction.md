# Reduction to regular identities for a realized cuspidal source

`kpRealizedRegularReduction` proves `KPRealizedRegularReductionStatement`.
It deduces `KPSquareIntegrableLiftExistenceStatement` from
`KPRealizedRegularStatement`. The latter is an input to the proof here.

## Comparison input

Over a totally complex number field containing the $n$th roots of unity,
fix the trace cover data, a distinguished finite place $w$ and a finite list
of distinct places that includes all places dividing $n$ except possibly
$w$. At least one listed place differs from $w$. The prescribed components
away from $w$ are supercuspidal with trivial scalar action. There are also
two distinct tame auxiliary places outside this list and $w$, with such
components and fixed `IwahoriPair` tests.

`KPTraceCoverData.RealizedRegular` asks for regular trace identities given
a cuspidal realization with unitary central character, trivial split central
action, integral fixed vectors elsewhere and the indicated local components
up to realized unramified twists. The comparison uses matching pairs at the
listed places. `auxiliaryWeight` includes the two fixed traces on each side,
with all source traces taken in the twisted models. The identities have the
form `HasKPRegularWeightComparison` with positive degrees, Weyl Jacquet
support, a spherical source and constant product of powered tuple entries
on active indices with nonempty exponent multiset. Spectral multiplicities
are natural numbers. All the spectral data are fixed as the matching pairs
vary. No specific extra place is part of the conclusion of this hypothesis.

## Proof

Choose the two tame places outside the prescribed finite set and use
`iwahoriAuxiliary` to obtain components and tests. Globalize all the
components together by `kpGlobalizeComponents` using the inverse of
`adicComparison` at each place. A supercuspidal component is available at
either auxiliary place. The global realization therefore supplies the data
required to apply `RealizedRegular`.

By `twistedLinear_iwahoriPair`, each fixed source trace is unchanged by
its twist. Its nonzero value divides each corresponding covering trace
with natural quotient by `IntegralPair`. In
`RegularAuxiliaryComparison.cancel`, absorb the two quotients into the
multiplicity and cancel the product of the source traces in every summable
identity. `removeRegularPlace` then isolates the spherical terms and
untwists the varying factors.

Finally use the two lists of `KPIntegralComparisonReduction`, first
omitting $w$ and then adjoining it. Keep the same prescribed components
at the common places. The two comparisons give `Paired`, and taking the
identity twist in `Realizes` allows `kpAdelicComparisonReduction` to apply.
