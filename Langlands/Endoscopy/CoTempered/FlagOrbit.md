# Compact orbit volumes of rational flag integrals

In the comparison of maximal and refined standard operators in AGIKMS,
Theorem 6.5.1, the measure has to be tracked through conjugation. The
compact open subgroup is fixed on the side of the original integral.
In particular, no stability of that subgroup under a Weyl lift is needed.

For a lift from \(D\) to \(E\), `StandardIntegral.orbit` is the image of
the intersection of \(K\) with the pulled back target radical in the
quotient by its intersection with \(D.N\). `OrbitMass` records its
volume and right invariance on this quotient. `ofOrbit` pulls this
test back to the maximal radical by the inverse conjugation `back`.
The orbit is open, and a nonzero finite prescribed volume makes it a
valid test in `Radical.ofMass`. The quotient chart comes from the
reflection, for either the maximal or the refined pair of radicals.

`FlagSeries.OrderedEdge.orbitMass` computes the test for the integral
in its original convergence region. The algebraic radicals give the
two subgroup covers. These give right invariance of the intersection
Haar measure, hence of the compatible quotient measure. The compact
orbit has exactly the volume specified in the ordered edge data.

`FlagTorus.Frame.Rectangle.bottom_mass` applies this result to the
bottom arrow of the six integral families. `bottomRadical` therefore
requires only a volume on the maximal radical for the measure comparison.
It also uses the matching lift and radicals and an intertwining map of
inducing representations in chamber coordinates. The volume identity
for any specified self-dual measure remains to be supplied.
