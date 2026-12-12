# Determinant windows for the cover and its lifted tori

`kpDeterminantWindow` consists of the elements of a cover $E$ of
$\mathrm{GL}_r(F)$ with coefficients in $\mu_n$ whose projected determinant
has order in $[0,rn)$. This interval is adapted to the actual center $Z$ of
$E$. The central element furnished by `exists_kpCentralDeterminantOrder_uniformizer`
has degree $rn$, and `isCompact_kpCentralDeterminantOrder_ker` gives compactness
of the degree-zero part of $Z$ in positive rank when $n\ne 0$ in $F$.

The order is continuous because the order map on units has open kernel and
the determinant and cover projection are continuous. This gives a clopen
window, which is invariant under conjugation by additivity of order.
`isHaarMeasure_map_kpDeterminantWindow` applies the quotient construction of
`DegreeWindowHaar` to obtain Haar measure on $E/Z$. For a closed subgroup
$J$ containing $Z$, the same argument applies to $J/Z$. In Lean the center is
expressed there as `Subgroup.subgroupOf (Subgroup.center E) J`. The proof
transfers the compact kernel and central element along the inclusion into $J$.

For $J/Z$ compact, `normalized_integral_subgroup_kpDeterminantWindow` computes
the normalized integral of a measurable complex function on that quotient by
integrating its pullback on the subgroup window and dividing by the window's
mass. Haar uniqueness gives a positive scalar relating the pushforward to the
specified quotient measure. This scalar cancels between the integral and the
total mass. The formula supplies the normalization used for each elliptic torus
in `KPEllipticOrthogonalityStatement`.
