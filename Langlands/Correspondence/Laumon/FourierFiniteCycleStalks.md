# Stalks of the specialization triangle at a finite target point

Let \(M\) be a bounded constructible complex on \(A' = \mathbb A^1_k\), and let
\(a \in \kappa\) lie over a closed point \(z\) of \(A'\) for a finite extension
\(\kappa/k\). The specialization sequence in Laumon (1987), (2.3.2), printed
pp. 159–160, comes from the triangle whose first two terms are the geometric
special and generic stalks. The module formulates their comparison with the
stalk dimensions of `EulerPoincare` on the identity chart of the target trait.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

`finiteTargetTraitComplex` pulls \(M\) back to \(S_a\) along
`finiteFourierTargetTrait`. The first two vertices of its specialization triangle
are the restriction of the strict chart pullback to the special fibre and the
nearby cycles on that fibre. `finiteTargetSpecialStalkCohomology` and
`finiteTargetNearbyStalkCohomology` take their `pointStalkCohomology` in degree
\(n\) at `finiteFourierTargetPoint κ`.

`FiniteTargetSpecialStalkStatement` asks that the first module be finite over
\(\Gamma(\Lambda)\), for \(\Lambda = \overline{\mathbb Q}_\ell\) as a condensed
ring, and that its dimension equal `stalkDimension` at \(z\).
`FiniteTargetNearbyStalkStatement` asks for the corresponding finiteness and
equality with the dimension of `genericStalk` of the degree-\(n\) cohomology
sheaf of \(M\). These comparisons are hypotheses of
`FourierFiniteCycleRankReductionStatement`.

`pointStalkCoefficientTriangle` applies three functors to a triangle. It pulls
back to the point, pushes forward to `Spec ℤ`, and applies the right derived
coefficient sections. Its vertices are the corresponding stalk coefficient
complexes. `pointStalkCoefficientTriangle_distinguished` applies preservation of
distinguished triangles at each step, using the triangulated structure on the
right derived sections obtained from \(K\)-injective resolutions.
