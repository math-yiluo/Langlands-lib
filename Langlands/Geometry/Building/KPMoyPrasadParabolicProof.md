# Parabolic factorization in translated apartment charts

`Langlands.Geometry.Building.moyPrasadParabolicDecomposition` proves
`MoyPrasadParabolicDecompositionStatement` from
`Langlands.Geometry.Building.KPMoyPrasadParabolic`. It treats a supplied
centralizer filtration satisfying `SatisfiesFiltrationAxioms` and parahoric
building data satisfying `SatisfiesApartmentAxioms` over a nonarchimedean
local field. The motivating product is Moy–Prasad, *Jacquet functors and
unrefined minimal K-types*, Theorem 4.2, pp. 105–106. The positive-depth
input follows Kaletha–Prasad, *Bruhat–Tits theory*, Proposition 13.2.5(5)–(6),
pp. 468–469, in the formulation of `KPMoyPrasadLeviProof`. The statement
page gives the normalization, root conventions and scope of the comparison.

## One chart for the pair

`semistandardSpectralDynamicCoverage` represents the two intrinsic triples
by cocharacters of the fixed split torus. Their Levi functors agree, and
the intersection of the rational parabolics equals the rational Levi.
By `oppositeDynamicParabolicUniqueness`, the second parabolic and radical
are the dynamic parabolic and radical for the opposite of the first
cocharacter. `exists_generic_standardFace_realizing` refines the first
cocharacter to a generic direction and a face. The comparison with
standard subgroups in that direction and its negative identifies both
radicals and both parabolics as subgroup functors.

This also represents the standard Levi as the dynamic centralizer.
`isLeviRestriction_leviApartmentProjection` now supplies an actual point
in the restricted apartment for each ambient point. This choice works
for every depth and every rational translate.

## Surjectivity and the three factors

In `MoyPrasadParabolic.standard_factors`, fix the chart and the restricted
point. At each positive depth, `moyPrasadRadicalDepthProduct_surjective`
uses the ordered root product covering the entire depth group. The two
radical depth groups include the contributions of both roots in every
multipliable block. `moyPrasad_intersections_and_iwahori_of_surjective`
gives the radical intersection equalities and the bijection on the three
intersections. `moyPrasadLeviIntersection` gives the Levi intersection as
the image of the Levi filtration at the restricted point.

For the strict group at \(r\ge 0\), antitonicity makes the weak groups at
\(s>r\) directed by taking the minimum of two such depths. `mem_strict`
therefore gives a single witness \(s>r\) for each element. In `inf_strict`
the same witness gives the intersection identity for each of the three
unions. In `strict_bijective` it gives three factors already at that weak
depth. Ambient injectivity of the standard triple product gives uniqueness
even if different witnesses are used. This also proves the assertion at
\(0+\) using only positive weak depths.

## Topology and translation

`isTopologicalIwahoriDecomposition_of_bijective` restricts the open-cell
homeomorphism to the bijection in each case, including strict depth.
For `reverse_product` the coordinate map sends \((n,m,v)\) to
\((v^{-1},m^{-1},n^{-1})\). Composing the first product with this
homeomorphism and with inversion in the target gives the second product.
Finally `conj_product` intertwines multiplication with the restrictions of
one conjugation homeomorphism to the three intersections and the target.
Injectivity of conjugation makes subgroup images commute with intersection,
giving the translated factor identities in `translated_factors`.
