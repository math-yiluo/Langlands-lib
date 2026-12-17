# Composing comparisons of similitude covolumes

`TraceCovolumeComparison` asks for equality of the masses of the counting
quotients for all trace-compatible slice measures of two involutions on
the same finite-dimensional rational algebra. This is the conclusion in
`UnitarySimilitudeInnerTwistCovolumeStatement` for a fixed pair. The
construction below concerns a simple algebra and a first involution of
the second kind.

Suppose the first comparison is with a hermitian twist, and a second
comparison starts at that twist. `TraceCovolumeComparison.trans_twist`
proves the composite comparison. To make the two comparisons use the same
intermediate measure, begin with the finite measures of the outer pair
and their common order $\Lambda$. `exists_finiteTraceCompatible_twist`
uses `exists_traceCompatible_localTraceProducts` and transfers the finite
condition to $\Lambda$. Uniqueness of Haar up to scale matches the first
measure by multiplying both new finite factors by one positive scalar.
This multiplies the trace volumes by its square.

At a common sufficiently divisible level, choosing a basis of the first
Lie lattice gives finite compatibility between the middle and last groups
by transitivity of equality. `exists_stableOrder_twist` applies the split
order construction with an even multiple clearing the denominators of the
inverse twisting unit. Order independence transfers the middle-to-last
compatibility to this stable order.

All three real factors can now be taken of density one.
`exists_sliceTraceQuotient` supplies three quotient measures. Composing
the two comparisons at these measures witnesses `HasEqualTraceCovolumes`.
Its `covolume_eq` lemma gives the result for the given outer measures.
This reasoning also allows infinite quotient masses.

`TraceCovolumeComparison.of_algEquiv` specializes
`similitudeCovolume_eq_of_rational_algEquiv` to the comparison relation.
