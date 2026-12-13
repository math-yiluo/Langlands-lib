# Fixed-centre trace comparison for an ordered triple of places

`KPFixedCentreTraceComparisonStatement` states a sufficient form of the spectral
input for the finite-place argument in Flicker–Kazhdan, *Metaplectic
correspondence* (1986), §28, pp. 105–106. Its hypotheses are precisely those of
[`KPFixedCentreIrreducibleMeticGlobalLiftStatement`](KPFixedCentreIrreducibleMeticGlobalLiftStatement.md),
including the prescribed compatible central characters, irreducible metic
witnesses everywhere at finite places and three distinct essentially
square-integrable places. Write the ordered places as \(a,b,d\), with the
supercuspidal component at \(a\).

The conclusion is [`HasKPFixedCentreAuxiliaryTrace`](KPFixedCentreAuxiliaryTrace.md)
for this order. The finite set of free places can be enlarged to contain any
prescribed finite set away from \(a,b\), and always contains \(d\). The local
targets there are lifts of components of the cuspidal realization, with the
ordinary component at \(d\) essentially square-integrable. The product identity
counts actual summands with coefficient one. They have the prescribed central
action, an elliptic component at \(a\), and the required lifting property
outside the free set except possibly at \(b\). Their closed span accounts for
all competitors in the same sector elliptic at both auxiliary places and
lifting outside the free set and the auxiliary places.

This formulation packages the input **after** matching and normalization. It
requires more information than the equality up to scale in
[`KPTraceComparisonStatement`](KPTraceComparisonStatement.md). In particular,
the span condition concerns the whole specified class of subspaces in the
adelic Hilbert space, so any argument fixing infinite components in passing
from (20.0) to (20.1) on p. 86 must account for those of the competitors.
This file does not establish that spectral input.

`KPFixedCentreTraceComparisonStatement.globalLift` proves the implication to
the fixed-centre theorem. Apply the comparison first to the given triple, then
precompose the triple with the transposition of 1 and 2. Injectivity survives
composition, and the witness at the first place retains supercuspidality because
the transposition fixes 0. The two resulting systems meet the hypotheses of
`HasKPFixedCentreAuxiliaryTrace.globalLift` since injectivity gives \(b\ne d\).
That lemma gives the full conclusion, including equality of subspaces.
