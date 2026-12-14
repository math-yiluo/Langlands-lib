# The dimension bound by simultaneous intertwining

`kpIsotypicHeckeBound` proves the [local Hecke bound](KPIsotypicHeckeBoundStatement.md).
Write \(V=E^K\) for the Hilbert fixed space and \(F=W^K\) for the fixed
space of the smooth representation \(\tau\). Admissibility makes \(F\)
finite dimensional. Each intertwiner \(T:W\to E\) restricts to a linear
map \(j_T:F\to V\). With \(e\) smooth averaging and \(P\) orthogonal
projection, `map_averageMap` gives
\[
 j_T(ew)=P(Tw).
\]
Consequently a bounded operator on \(V\) vanishing on all images of the
\(j_T\) is zero. Its composite with \(P\) has closed kernel containing
the dense sum of the images of the original \(T\).

Consider the algebra of bounded operators \(a\) on \(V\) for which there
exists a single \(t\in\operatorname{End}(F)\) with \(a j_T=j_T t\) for
every \(T\). Addition and multiplication use the corresponding operations
on witnesses. The compression of \(\pi(g)\) has witness
\(e\tau(g)|_F\). The adjoint of a compressed translation is the compressed
inverse translation, so `heckeAlgebra_le` puts the entire Hecke algebra
\(A\) inside this algebra.

The compatible pairs \((a,t)\in A\times\operatorname{End}(F)\) form a
linear subspace whose projection onto \(A\) is surjective. Projection to
\(\operatorname{End}(F)\) is injective by the density argument. Hence
\(\dim A\leq (\dim F)^2\). If this bound is at most one, the identity
spans \(A\) whenever \(A\) is nonzero. The zero algebra satisfies the
same scalar conclusion directly.
