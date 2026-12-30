# Facets from small positive Lie lattices

`ParahoricBuildingData.facetRel_of_lieFiltrationReal_eq_small` concerns two
points \(x,y\) of a single apartment of a parahoric building datum satisfying
the apartment axioms. Use the Moy–Prasad Lie lattices constructed with the
centralizer model, affine root group model and minimal congruent order
statements. If the lattices agree for each rational depth \(0<q\le\epsilon\)
for some positive rational \(\epsilon\), the points are in the same facet.

`ParahoricBuildingData.filtrationModDouble` denotes the set
\(U_{a,x,t}U_{2a}\), with the trivial second factor when \(2a\) is
not a root. Its membership test seeks \(k\in U_{a,x,t}\) with
\(k^{-1}g\in U_{2a}\).

The facet criterion is a consequence of the root block comparison in
`KPLieLatticePointSeparation` and the definition of the affine roots in
`KPApartment`. At one such depth, equality of lattices gives equality of the
blocks for the indivisible roots. For a root without a double, the block
comparison results recover the root filtration directly, using the double
component of the block for its half if the root is divisible. For a
multipliable root \(a\), take \(g\in U_{a,x,q}\). In the common block write
its quotient coordinate as the sum of the quotient coordinate of
\(k\in U_{a,y,q}\) and the double-root coordinate of
\(w\in U_{2a,y,q}\). Subtract the quotient coordinate of \(g\).
Disjointness makes the double-root coordinate zero. The kernel of the
quotient coordinate now gives \(k^{-1}g\in U_{2a}\).
This proves `filtration_mod_double_of_lieFiltration_eq`, with the trivial
subgroup in place of \(U_{2a}\) when \(2a\) is absent.

Suppose \(\psi(x)>0\) for an affine root \(\psi\) with derivative \(a\).
Choose \(0<q<\min(\psi(x),\epsilon)\) rationally. Every element of
\(U_\psi\) lies in \(U_{a,x,q}\), hence agrees modulo \(U_{2a}\) with an
element of \(U_{a,y,q}\). If \(\psi(y)\le 0\), this last group is contained
in \(U_\psi^+\). The resulting inclusion \(U_\psi\subseteq U_\psi^+U_{2a}\)
contradicts the defining condition on an affine root. Interchanging the
points and also applying the comparison to \(-\psi\) gives equality of all
signs, as required by `AffineRootSystem.facetRel`.
