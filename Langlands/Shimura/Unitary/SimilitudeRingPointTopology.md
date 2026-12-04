# Similitude scheme points with the scheme point topology

`Langlands.Shimura.Unitary.SimilitudeRingPointTopology` (namespace
`Langlands.Shimura.AlgebraInvolution`) defines
`similitudeSchemePointHomeomorph b σ`: for an `R`-algebra `A` with a finite
basis `b` and an involution `σ`, and a commutative topological `R`-algebra `S`,
a homeomorphism from the `S`-points `RingPoint R (SchemeModel.groupScheme b σ).X S`
of the similitude group scheme, with the Library's scheme point topology
`schemePointTopology`, to the similitudes `σ.Points S` of `S ⊗[R] A` with their
unit topology.

## Construction

The Library module `Langlands.Shimura.Unitary.SimilitudePointTopology` gives
the homeomorphism `SchemeModel.affinePointsHomeomorph b σ` from the group points
`affinePoints` of the similitude group scheme, with the global-function
evaluation topology, to `σ.Points S`. The Library homeomorphism
`GroupScheme.affinePointsRingPointHomeomorph`
(`Langlands.GroupScheme.AffinePointRingPointComparison`) identifies these group
points, by the identity on points, with `RingPoint` carrying the affine point
topology. For an affine scheme the scheme point topology equals the affine
point topology (`schemePointTopology_eq_affine`), so the composite is
continuous in both directions for the scheme point topology.
