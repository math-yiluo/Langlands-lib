# Ordinary tests with prescribed traces at the auxiliary places

The choice of two pseudo-coefficients in Flicker and Kazhdan,
*Metaplectic correspondence* (1986), §28, p. 105, is used with the local
conditions of the comparison in §§18 and 20. `RealizesKPTraceRow` describes
one ordinary test at a time. On a given set of indices its trace is one
for the representations equivalent to the selected member and zero for
the others. Its regular nonelliptic orbital integrals vanish. The two
propositions in the definition switch on the supercusp form condition
and vanishing on the singular set, respectively, in the conventions of
[trace comparison](KPTraceComparisonStatement.md).

## First place

`exists_kpSupercuspTraceRow` assumes the selected representation is
supercuspidal. The family consists of irreducible admissible representations
with the same central character. The [cut-off coefficient construction](../../BaseChange/SupercuspidalCutoffPseudoCoefficient.md)
gives a supercusp form with trace one on the selected member and zero on
inequivalent members. Equivalence transports the trace one. Vanishing
constant terms imply orbital vanishing, which [quotient measure comparison](KPFixedCentrePseudoTests.md)
extends to every regular right-invariant measure on the quotient.
The conclusion holds on the entire family, without a finiteness assumption.

## Second place

`IsKPAuxiliaryPseudoFamily.exists_regularTraceRow` starts with an ordinary
pseudo-coefficient family of irreducible representations. Suppose the
requested indices involve only finitely many equivalence classes.
[Interpolate](KPFixedCentreInterpolation.md) the selected pseudo-coefficient
on a finite list of representatives and transport trace equality by
equivalence. The resulting test is supported on the regular elliptic set,
so vanishes on the singular set. A nonelliptic orbit avoids the support
by conjugation invariance of regular ellipticity, giving orbital vanishing.

These constructions do not supply a supercusp form for a nonsupercuspidal
selected member or establish finiteness of the types in a global comparison.
The covered functions and matching are separate requirements.
