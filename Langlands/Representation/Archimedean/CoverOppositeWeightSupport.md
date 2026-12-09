# Support of the opposite weight

`ParabolicPair.IsAmbientRegular` says that every ambient algebra element
commuting with the chosen split exponential also commutes with the entire
split component. For a minimal pair satisfying this condition,
`mk_mem_range_coverOppositeCompactCoordinate_of_weight_ne_zero` places the
compact coset of every nonzero point of the determinant weight in the open
opposite logarithmic chart. The result holds on any finite central cover.

Nonvanishing of the compression determinant gives an ambient factorization
of the compact unit as an opposite unipotent displacement times a unit in the
convergent conjugation subalgebra. Take the compact factors after translating
by positive powers of the lifted regular split exponential. Removing the
opposite displacement from each compact factor gives an element of the
convergent subalgebra. The conjugated displacement tends to the identity.
Compactness gives a cluster point of the compact factors, and closedness of the
subalgebra places its image in the subalgebra. The dagger involution and the
inverse of the compact unit give convergence in the other direction, so the
cluster point commutes with the split exponential. Ambient regularity puts
the cluster point in the compact Levi. Openness of the opposite chart then
places a translated coset in the chart. Conjugation of the opposite unipotent
group by the split component takes the original coset back into the chart.

This is an internal support calculation for the compact localization used in
Bernstein–Krötz, *Smooth Fréchet Globalizations of Harish-Chandra Modules*,
Theorems 12.2–12.3, pp. 57–60. It uses the ambient compression factorization in
`CoverOppositePeakCompression` and the lifted quotient chart in
`CoverOppositeCell`.
