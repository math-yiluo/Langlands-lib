# Tame pairs for a spherical cuspidal family

For the local data of `KPTraceCoverData`, `IsTameSeriesPair` records a
linear principal series on the absolute-value completion and a genuine
principal series of the twisted cover. Both are irreducible. The genuine
series is admissible and has a one-dimensional space of integral fixed
vectors. The relation between the two is `IsKPTameTupleSeries`, which
specifies the canonical inducing subgroup and the character on diagonal
powers. This is a relation on inducing data. It does not assert the
distributional character identity.

`exists_tameSeriesPair` constructs the genuine member for an irreducible
linear series at a tame place under the rank and twist coprimality condition.
The comparison between the two completions must be a homeomorphic field
isomorphism. The general construction of `KPTameTupleSeries` applies since
the matrix map induced by the inverse field isomorphism is surjective,
so irreducibility passes back to the original linear series. The proof
uses `completion_topology_eq` for continuity in the p-adic field model,
the kernel defect formula for the inverse arithmetic Hilbert symbol,
and `steinbergKPCocycle_eq_twist_zero` to identify the cocycle with the
parameter-$c$ Steinberg cocycle.

`exists_cuspidal_tameSeriesPair` applies this construction to the ordered
tuple supplied by `KPSphericalCuspidalFamily.exists_principalSeries` at a
tame place outside the finite set. The tuple has the prescribed eigenvalues
and weakly increasing norms. Pulling back its linear member realizes the
local component of the given cuspidal realization.
