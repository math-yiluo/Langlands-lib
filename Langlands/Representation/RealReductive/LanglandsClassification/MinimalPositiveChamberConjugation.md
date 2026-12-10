# Compact conjugation into a minimal positive chamber

`MinimalPositiveChamberConjugationStatement` says that the compact adjoint
orbit of a dagger-fixed Lie algebra element meets the closed positive chamber
of a prescribed minimal parabolic pair.

The proof `minimalPositiveChamberConjugation` uses the compact maximization
argument of `PositiveCartanChamber`. It maximizes the trace pairing of the
orbit with the regular element of the minimal pair. The first-variation
condition makes the maximizer commute with that element. Regularity and
maximal abelianness put the maximizer in the split subspace. On a nonzero
vector in each positive root space, the second-variation inequality gives
nonnegativity of the root evaluated at the maximizer.
