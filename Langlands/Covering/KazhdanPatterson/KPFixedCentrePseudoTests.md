# Ordinary pseudo-coefficients for the two auxiliary places

The selection by pseudo-coefficients in Flicker and Kazhdan, *Metaplectic
correspondence* (1986), §28, p. 105, calls for tests that distinguish local
types. This module constructs ordinary tests for a family of irreducible
square-integrable representations of $\mathrm{GL}_r(F)$ with one central
character. It treats positive rank over a nonarchimedean local field of
characteristic zero. The family may be infinite and the representation
spaces may vary.

## Traces and orbital integrals

`IsKPAuxiliaryPseudoFamily` requires a pseudo-coefficient for each member
with vanishing regular nonelliptic orbital integrals and with trace on
each member equal to the indicator of equivalence to the selected one.

`exists_kpAuxiliaryPseudoFamily` uses the twisted trace Paley–Wiener
reduction through Jacquet descent and the discrete Paley–Wiener theorem.
As in the construction of [cuspidal pseudo-coefficients](../../BaseChange/CuspidalPseudoCoefficientExistenceReduction.md),
one obtains a pseudo-coefficient annihilating the properly induced
characters. This implies orbital vanishing for compatible quotient
measures. At each regular semisimple element the centralizer is closed
and commutative. Choose a Haar measure on it and a compatible quotient
measure. Every nonzero regular right-invariant measure on that quotient
is a positive multiple of the chosen one. Scaling the integral, and
treating the zero measure separately, gives precisely the vanishing
condition of [trace comparison](KPTraceComparisonStatement.md).

Square-integrable representations are tempered. The pseudo-coefficient
therefore has trace zero on each inequivalent member, and invariance of
the distribution character under equivalence gives trace one on every
equivalent member.

## Combining the two places

`IsKPPseudoWeight` records a symmetric matrix of zeros and ones with
diagonal entries one. The rows of the trace matrix have this property.
Entrywise multiplication preserves it, so the two tests indexed by the
same member can be taken together. With `none` indexing the source and
`some i` indexing the summands, `IsKPPseudoWeight.separates` verifies the
[auxiliary separation condition](KPFixedCentreSelection.md). Indeed the
row for a missed summand has entry one on that summand and zero on the
source by symmetry. Its other entries are nonnegative.

This proves neither the supercusp form condition nor pointwise vanishing
on the singular set. Transfer to the cover and a global weighted trace
identity are separate questions.
