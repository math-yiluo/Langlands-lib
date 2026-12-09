# Purely finite factors in Kazhdan–Patterson sections

`kpCommute_archimedean_finite` proves that lifts with disjoint archimedean
and finite support commute. In the product of local covers, one component
at each place lies over the identity and hence belongs to the central
coefficient group. Commutation descends to the adelic cover.

The inverse image of the finite integral subgroup with archimedean
component \(1\) is compact by properness of the finite central covering.
The right cosets of the prescribed level cover it by relative
neighborhoods, so finitely many suffice.

`kpFiniteSliceRepresentatives` constructs a finite set \(R\) of purely
finite lifts. Here a purely finite lift projects to \(1\) at the infinite
places, and a purely archimedean lift projects to \(1\) at the finite
places. For every purely finite \(b\) there are \(t\in R\) and
\(s\in\mathbb C^\times\) such that \(f(ab)=s f(at)\) for every purely
archimedean \(a\) and every section \(f\) of the fixed inducing
character that is right invariant under the prescribed level.

The proof applies finite adelic Iwasawa decomposition to the projection
of \(b\). The canonical Borel unipotent splitting lifts its unitriangular
factor. After lifting the diagonal factor, the residual factor lies in
the compact preimage. Intersecting the conjugates of the right level by
the finitely many compact representatives gives a level for the
diagonal reduction of `kpDiagonalFiniteRepresentatives`. The unipotent
and right-level invariances remove those factors, and
`exists_scalar_kpRationalPowerCenter` gives the scalar from the
rational-power left factor.
