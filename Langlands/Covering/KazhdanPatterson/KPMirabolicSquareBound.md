# Square sums on determinant slices of the mirabolic group

In `Langlands.KazhdanPatterson.MirabolicRank`, `Cover.size` is the normalized absolute determinant of the linear part of an element of a covered mirabolic group. It is multiplicative, equals one on column shifts, and restricts to the corresponding absolute determinant on the predecessor by `determinant_projection`.

`HasSquareBound C ρ ℓ` requires a finite upper bound for
\[
  \sum_i |\ell(\rho(g_i)v)|^2
\]
for every vector, identity neighborhood in the projected mirabolic, and fixed absolute determinant. The bound is uniform over finite families of that size for which the relative projections of distinct elements lie outside the neighborhood. `HasSquareBound.translate` gives the same property for the functional composed with any representation operator. Left translation preserves relative projections and multiplies the absolute determinant by a constant.

`KPMirabolicSquareBoundStatement`, proved by `kpMirabolicSquareBound`, says that in positive column dimension any nonzero functional with this property detects some column difference. This is an internal criterion for the input to `kpColumnFunctionalNonzero`. For a compact open lattice box in the column space the additive quotient is infinite. Otherwise the column space would be a finite union of compact translates, and coordinate projection would give a compact infinite Hausdorff topological field, contradicting `DivisionRing.finite_of_compactSpace_of_t2Space`. Pull the lattice box back by the last-column map to obtain a neighborhood of the identity. Shifts in different cosets give separated samples of size one. If every shift preserved the functional, a vector with nonzero value would give arbitrarily large square sums, a contradiction.
