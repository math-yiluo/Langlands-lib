# Analytic quotients of étale affine chart families: proof

`Langlands.Analytic.SpaceAnalytification.spaceAnalytificationChartQuotient` proves
`Langlands.Analytic.SpaceAnalytification.SpaceAnalytificationChartQuotientStatement.{u}`
in every universe `u`. Given a family of étale affine charts `x i : Spec A_i → X` of a
separated algebraic space `X` over a complete ultrametric nontrivially normed field `K`,
with finite polynomial presentations `P i` of the `A_i`, the theorem supplies an analytic
space `Y` in the Library's localized category and étale maps
`π i : Spec(A_i)ᵃⁿ ⟶ Y` that are jointly surjective on points. Each presheaf fibre
square `Spec B = Spec A_i ×_X Spec A_j` whose algebra `B` has a finite polynomial
presentation analytifies to a pullback square over `π i` and `π j`.

## Proof

The theorem is the application of
`ChartQuotient.spaceAnalytificationChartQuotient_of.{u}`
(module `Langlands.Geometry.Analytic.SpaceAnalytificationChartQuotientReduction`) to its
two hypotheses, both theorems of the Library:

- `Langlands.AlgebraicGeometry.AlgebraicSpace.separatedElementaryEtalePoint.{u}`
  (module `Langlands.AlgebraicGeometry.AlgebraicSpace.SeparatedElementaryEtalePointProof`),
  which proves `SeparatedElementaryEtalePointStatement.{u}`;
- `Langlands.Analytic.SaturatedAtlasPresentation.etaleHomSheaf.{u, u}`
  (module `Langlands.Geometry.Analytic.EtaleHomSheafProof`), which proves
  `EtaleHomSheafStatement.{u, v}` for independent universes and is used here with both
  universes equal to `u`.

The reduction chooses, for each prime of each given chart, an elementary étale chart
of `X` together with a prime of the fibre product of the two charts lying over both
specified primes. At each analytic point centered at the elementary prime, compactness
of the relation over a compact neighbourhood allows shrinking to an open neighbourhood
on which the analytified self-relation is trivial. The reduction intersects this
neighbourhood with the open image of the projection from the analytified fibre product
with the given chart.

The analytified fibre products of the elementary charts, restricted to these open
pieces, give the overlaps of a gluing datum. The Hom-sheaf property identifies the
overlap projections, which are étale monomorphisms, as open immersions, and it descends
compatible maps to the glued space along étale covers of the given chart
analytifications. The assembly proves that the resulting maps are étale and jointly
surjective and that they have the pullback property. See
[SpaceAnalytificationChartQuotientReduction](SpaceAnalytificationChartQuotientReduction.md)
and [SpaceChartQuotientAssembly](SpaceChartQuotientAssembly.md).

## Relation to the literature

The statement is the chart-form specialisation of the existence part of Conrad–Temkin,
*Non-archimedean analytification of algebraic spaces* (2009), Theorem 4.2.2, p.20, as
derived in
[SpaceAnalytificationChartQuotientStatement](SpaceAnalytificationChartQuotientStatement.md).
The implemented route differs from the source's. Conrad–Temkin reduce, by Lemma 4.2.3
and Lemma 4.3.3, to quotients by free actions of finite groups (Theorem 5.1.1). The
Lean proof instead glues relation-trivial analytic open pieces of elementary étale
charts in the sense of Stacks Project, Decent Algebraic Spaces, Lemma 68.11.4
(Tag 0BBP), and uses the étale sheaf property of morphisms to an analytic space
(Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §4.1;
Conrad–Temkin, Theorem 4.1.2) for the descent steps.
