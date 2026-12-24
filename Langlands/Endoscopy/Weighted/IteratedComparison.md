# Comparing cycles after iterated enlargement

The comparison of Mœglin–Waldspurger I.6.3(13) uses two successive
enlargements in the diagram calculation and a single enlargement on a
common root system. This module gives maps between these descriptions
and reduces equality up to boundary to the original coordinates.

`compare_first` treats a single enlargement. Two cycles with equal
auxiliary points differ by the boundary of $(u,1)$ if their original
components satisfy the corresponding cochain and point equations for
$u$. Indeed the auxiliary cochain is determined by the point. Its value
stays unchanged because the right term of the triangular action kills
the original differential. `compare_iterated` applies this observation
after reassociation and transports the equality back. The boundary
then comes from $((u,1),1)$.

`Map.followedBy` composes the maps in cochain order. `forward` first
reassociates, projects to the retained coordinates and lifts their
transport. `backward` lifts a transport in the other direction, extends
by unit coordinates and undoes the reassociation. These constructions
can use different base maps. For cycles with unit auxiliary points,
`forward_boundary` and `backward_boundary` apply the preceding criteria.
Only the base equations remain as comparison hypotheses.
