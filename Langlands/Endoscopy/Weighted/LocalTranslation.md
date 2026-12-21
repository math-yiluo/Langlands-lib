# Common translations for a local Lie class

For a local Lie family \(U\), a regular parameter \(b\) and a rational
Levi class \(c\), `LocalLieFamily.stabilizerTorus` chooses a maximal
torus \(T\) representing the Levi centralizer of the chosen representative.
The choice comes from `localStabilizerChart` applied to a toral lift
of \(b\), using `GeometricLie.weylUnitCentralizer`. It is made over
the base field \(F\) independently of any extension.

Write \(v\) for the map given by the orders of the rational characters
of \(T\). The translation group is the image of \(v\), written
multiplicatively. Its associated positive integer `StabilizerTorus.period`
is the product of a period of the absolute Galois action on the
geometric characters and the order of the torsion subgroup of
\(\operatorname{coker}(v)\).

Consider a finite Galois extension \(K/F\) in the separable closure,
an identification of the extended Levi pair with a second pair, and
standard measures on both local Lie families. Assume the orders are
unchanged under scalar extension and Galois automorphisms, and that
the upper ambient representative is obtained from the lower by
extension and conjugation by the image \(r\) of an upper Levi point.
If \([K:F]\) is one modulo the indicated product,
`StabilizerTorus.lattices` supplies translation lattices \(L,L'\)
complementary to the two largest compact stabilizer subgroups, with
\[
  r E_{\rm pt}(L(t))=L'(t)r
\]
for every translation parameter \(t\).

Indeed the degree condition implies surjectivity of character extension
by `TorusOrders.surjective` and coprimality to the torsion order. Thus
`TorusOrders.baseLattice` and `TorusOrders.extendedLattice` may use the
same torus representatives after scalar extension. The containment
conditions on stabilizers in the two local orbits allow the use of
`LeviExtension.stabilizerCharts`. Its compatibility on these
representatives gives the formula.
