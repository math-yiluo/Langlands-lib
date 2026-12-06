# Compact arithmetic components for the Harris division groups

Module `Langlands.Shimura.Unitary.HarrisCompactArithmeticComponents`.

`HarrisCompactArithmeticComponentsStatement` gives finiteness of the chart
index and discreteness and cocompactness of the real unitary stabilizers for a
division datum with Harris signature charts. Write \(G_1\) for the real
absolute-multiplier-one group, \(G_f\) for the finite adelic group, and
\(\Gamma\) for the image of the normalized rational diagonal in
\(G_1\times G_f\). For a compact open finite level \(U\), the chart index is
\(\Gamma\backslash(G_1\times G_f)/(G^u\times U)\), with \(G^u\) identified
with the real multiplier-one group. The open subgroup `normalizedLevelOpen`
uses the positive-multiplier locus within \(G_1\) as its real factor.

At a representative \((s,g)\), `rationalChartSubgroup` consists of rational
points whose finite component lies in \(gUg^{-1}\) and whose multiplier is
one. The image of this subgroup under the real embedding conjugated by
\(t^{-1}\), with \(t\) the real chart image of \(s\), is
`chartUnitaryLattice`. The real embedding is injective by injectivity of
scalar extension on rational points. Conjugating back by \(t\) embeds this
lattice in the discrete real arithmetic subgroup from
`HarrisArithmeticSubgroup`, so the lattice is discrete in the unitary
topology.

The compactness argument follows from
`compactSpace_harrisNormalizedAdelicQuotient`. The images of the open right
cosets form a disjoint open cover of that compact left quotient, so the
double-coset index is finite. Each slice is also closed. The map from the
open right subgroup to a slice, given by left translation by the
representative followed by the rational quotient map, induces a
homeomorphism from the quotient by the conjugate stabilizer onto the
slice.

The real unitary projection of the open right subgroup is continuous and
surjective. For a point of the conjugate stabilizer, the corresponding
rational point stabilizes \(gU\). Its real multiplier has absolute value
one by `abs_multiplier_of_mem_realArithmeticSubgroup`, so normalization
fixes its real coordinate. The real coordinate of its conjugate has
multiplier one by membership in the open right subgroup, hence the
rational point itself has multiplier one. Projection therefore maps the
conjugate stabilizer into `chartUnitaryLattice` and descends to a continuous
surjection from the compact slice quotient onto the real unitary lattice
quotient.

The finite chart index uses `FiniteProductTensorBijective.finite_doubleCosetQuotient` on the compact left quotient.
