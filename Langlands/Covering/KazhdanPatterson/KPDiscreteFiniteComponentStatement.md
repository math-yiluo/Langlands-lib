# Finite components of discrete summands on a Kazhdan–Patterson cover

`KPDiscreteFiniteComponentStatement` isolates the finite-place existence assertion
in `KPCuspidalSpectralComparisonStatement`. It applies to every irreducible closed
subrepresentation $X$ of the automorphic right action, without any condition on
cuspidality or the central character. It is the analogue for these covers of the
local occurrence question in `FinitePlaceFactorOccurrenceStatement`.

Use the number field, roots of unity, Steinberg data, Hilbert symbol compatibility,
tame levels and rational lift of `KPGlobalLiftStatement`. Assume the local covers
are topological groups with locally homeomorphic projections, the lifted levels
are almost everywhere open, and the automorphic quotient carries a finite right
invariant measure. Fix a finite place and local splitting data for the twisted
cocycle for which the specified change of local coordinates is a homeomorphism.

There exists an irreducible admissible complex representation of that twisted
local cover for which $X$ is isotypic along `kpFinitePlaceTwistedAdelicEmbedding`.
In the sense of `IsKPL2RightTranslationIsotypic` in `KPAdelicDiscreteSpectrum`,
there is a nonzero intertwining linear map into $X$, and the ranges of all such
maps span a dense subspace of $X$.
