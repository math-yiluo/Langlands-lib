# The endoscopic fibre of a strongly regular class

`Langlands.Stabilization.Local.XE` forms \(X^{\mathcal E}(\gamma)\)
relative to a choice of representatives and geometric realizations.
The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.3.2, printed p. 1152. The equivalence of pairs is
spelled out in vol. 1, I.4.9, pp. 90–91. The construction uses rational
charts for twisted spaces, with geometric conjugacy on the strongly regular
locus (I.4.4, p. 81).

## Choice of realizations

Fix a source twist \(\theta\) on \(M\), a twisted matrix L-group and a
central cocycle. `EllipticCharts.data` is a set of elliptic
`Endoscopy.Data.EndoscopicDatum` for that L-group and cocycle. The field
`separated` excludes repetitions up to equivalence of data. For each datum
\(D\), `OuterCharts` includes a quasi-split group \(H\) with geometrically
inner twist \(\phi\), a `NormData` chart from the source, and lifts of
\(D.\mathrm{Out}\) to `ChartIso φ φ`. This outer group is the quotient
of the actual automorphism group of the datum by the subgroup acting by
inner automorphisms on the dual endoscopic group (vol. 1, I.1.5, p. 9).
A lift acts in rational coordinates by a group scheme automorphism followed
by right multiplication by the displacement of the origin. The lifts must
preserve matching as in I.4.9 (3), with the identity and product laws
required up to geometric conjugacy.

The full fibre uses all relevant elliptic data once, with the group, norm
and outer lifts attached by endoscopic duality. The construction also
works for subfamilies. The choice of an exhaustive family, the association
of the charts with the dual data and the realization of the outer lifts by
duality are external inputs from the endoscopy of vol. 1, I.1.5 and I.4.9.
The fields of `EllipticCharts` and `OuterCharts` express the conditions
used in forming the quotient. They do not certify those external choices.

## Two quotients

Fix a regular source point \(g\) representing \(\gamma\). For the chart
`A` of one datum take all rational strongly regular points of the
endoscopic space related to \(g\) by `A.norm.Related`. This condition uses
a common geometric torus parameter. Multiplying the two conjugators by
further geometric conjugators proves `related_congr`, so matching depends
only on the two geometric classes. `A.Classes g` divides these points by
geometric twisted conjugacy in \(H\). In particular an auxiliary lift of
an endoscopic point plays no part in this class set.

For `transport`, the chart isomorphism carries a preserved geometric Borel
pair to a preserved pair at the image, and carries the full centralizer
embedding to a representative of the new fixed subgroup. Commutativity
and the torus property of the identity component are retained.
`transport_class` applies the base change of the chart isomorphism to a
geometric conjugator. The induced maps on classes thus define a group
action. `A.Orbits g` is its orbit quotient. The equivalence
`orbitOf_eq_iff` uses surjectivity from the automorphism group onto the
outer group to recover precisely equivalence of pairs for a fixed datum.
Finally `XE` is the disjoint union of these orbit quotients over the data.

`A.Free g` states the additional fixed-point condition used in vol. 1,
I.4.17, p. 111, for the elliptic comparison. `free_iff` identifies it with
freeness of the induced action on stable classes. Forming `XE` itself
requires neither freeness nor a choice of finite enumerations. There is
no measure or transfer-factor normalization in these quotients.
