# Relative indices of Lie lattices on a segment

This is a lattice calculation for the indices in `FacetHeckeFormula`.
Let \(p,v,q\) be toral points with \(v\) on the segment from \(p\) to
\(q\), and write \(L,M,N\) for their coordinate lattices at the same
rational depth. Affinity of each root implies \(L\cap N\subset M\).

Suppose an integral cocharacter invariant under the transport has as
positive roots exactly the roots increasing from \(p\) to \(q\).
The apartment descent theorem `Chart.Realizes.exists_inApartment` produces
a rational cocharacter. By `Chart.Coordinates.exists_radical_projection`
and `support_of_mem_radicalLie` we can split off the positive coordinates
of a rational vector in \(M\), keeping the result rational. These
coordinates satisfy the bound at \(q\). The remaining coordinates, including
the toral part, satisfy the bound at \(p\). Both parts still belong to \(M\).

Consequently \(M+N=(M\cap L)+N\). The second isomorphism theorem gives
\([M:M\cap N]=[M\cap L:M\cap L\cap N]\). Multiplying by \([L:M\cap L]\)
and using \(L\cap N\subset M\) proves `lattice_relIndex_segment_of_direction`.
