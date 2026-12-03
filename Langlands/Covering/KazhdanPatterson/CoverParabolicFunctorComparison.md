# Normalized functors in the whole covered group

This module compares the actual normalized parabolic functors in
`GenuineParabolicFunctors` with the full-root specializations of `kpLeviInduction`
and `kpLeviJacquet` in `CoverStandardFamily`. These comparisons identify
underlying smooth complex representations after forgetting the genuine
scalar-action certificates.

The full standard Levi equals the whole cover. Its root subset has no cuts,
so any two coordinates belong to the same block. `kpWholeLeviEquiv` is the
continuous group isomorphism given by the inclusion of that Levi.

For induction, `semidirectProjection_eq` compares the two projections to
the Levi on a factorization of a parabolic element as a radical element
times a Levi element. The split radical is a directed union of compact
subgroups by the compact-containment result in `CoverLeviParabolicGeometryProof`.
It is therefore unimodular, and `closedHalfCharacter_eq_comp_projection`
identifies the parabolic half modulus with the Levi half modulus composed
with the projection. The resulting equality of the inducing actions gives
an isomorphism of smooth induction. `GroupTransport.inductionIsoApp`
then transports induced functions by precomposition with `kpWholeLeviEquiv`.

For Jacquet restriction, both constructions on the cover itself use the
trivial-character coinvariant quotient and the inverse half modulus on the
Levi. `GroupTransport.jacquetIsoApp` transports that quotient to the full
standard Levi, retaining the representative of each coinvariant class.
Pullbacks along the subgroup identification and its inverse express both
actions on the same target Levi.

`kpNormalizedInductionShapeIso` and `kpNormalizedJacquetShapeIso` express the
comparisons for any block shape and its matching root subset. Such a subset
is supplied by `BlockShape.leviRootSubsetEquiv`. The comparisons are derived
from the semidirect and group-transport constructions in the Library
and apply to the normalized functors of Kaplan, Lapid and Zou, §5.1.
