# The system of maps on the vanishing cycles from its part over `Ω_s`

The module `Langlands.Correspondence.Laumon.VanishingCyclesTriangleReductionStatement` defines
two propositions about the vanishing cycles of the strict charts of
`Langlands.Correspondence.Laumon.VanishingCycles`. It states them and does not prove them.

## Notation

As in `Langlands.Correspondence.Laumon.VanishingCycles`: for a chart `f : X ⟶ Spec A` with
`ι : A →+* endStrictRing k`, `X^nr = strictChart ι f`, `i` is the inclusion of the special fibre,
`Ψ` the nearby cycles formed with the separable closure `Ω_s` of the generic field
(`traitNearbyModel ι f`), `Ψ_a` those formed with the algebraic closure `Ω_a`
(`algebraicTraitNearbyModel ι f`), and `Φ(K)`, `Φ_a(K)` the third vertices of the chosen
distinguished triangles `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` and
`Li^* K ⟶ Ψ_a(K) ⟶ Φ_a(K) ⟶ Li^* K[1]` on the two specialization maps
(`chartVanishingTriangle`, `algebraicChartVanishingTriangle`). `N_K : Ψ(K) ⟶ Ψ_a(K)` is the
generic-fibre comparison `nearbyGenericFibreComparison Λ ι f K`.

## The propositions

- `VanishingCyclesMapsStatement`: for every field `k`, ring `A`, map
  `ι : A →+* endStrictRing k`, scheme `X` and chart `f : X ⟶ Spec A`, there is
  `S : VanishingCyclesMaps ι f` with `S.IsFunctorial`, `S.IsEquivariant` and
  `S.IsCoefficientCompatible`. These are three of the four conjuncts of
  `VanishingCyclesMaps.IsSystem`: the maps `Φ(g)` of morphisms of complexes are third components
  of morphisms of triangles over `Li^* g` and `Ψ(g)` and preserve identities and composition;
  the action `φ_σ` on `Φ(B)` satisfies `IsVanishingCyclesAction` and is natural in `B`; the
  coefficient comparisons `T_a Φ(K) ⟶ Φ(T_a K)` are third components of morphisms of triangles
  over the pullback isomorphism and the coefficient comparison of nearby cycles, are invertible
  when the latter is, and are natural, equivariant and transitive. None of the three conjuncts
  involves the field `S.generic`, the generic-fibre comparisons `Φ(K) ⟶ Φ_a(K)`; the fourth
  conjunct of `IsSystem`, `S.IsGenericCompatible`, is about them.
- `VanishingCyclesTriangleReductionStatement`: `VanishingCyclesMapsStatement` and
  `NearbyGenericFibreComparisonStatement` (of `Langlands.Correspondence.Laumon.NearbyGenericFibre`)
  imply `VanishingCyclesTriangleStatement` (of `Langlands.Correspondence.Laumon.VanishingCycles`),
  all three in the same universe `u`.

## Provenance

In SGA 7 XIII, (1.4.2), pp. 97–98, Deligne forms the cone of a map of complexes of equivariant
sheaves of modules over a fixed coefficient ring, after replacing the map degreewise by a split
injection, and obtains a distinguished triangle with its long exact sequence; in §2.1.1,
pp. 98–99, this is applied to the specialization map from the restriction to the special fibre
to the nearby cycles, for bounded-below étale complexes with torsion coefficients prime to the
residue characteristic. That construction motivates `VanishingCyclesMapsStatement`, but the
proposition is a premise for the Library's setting and is not contained in the cited source: it
asks, for the chosen cones `Φ(K)` of the pro-étale specialization maps with condensed
coefficients, for maps of inputs that are functorial and compatible with the triangles
(`IsFunctorial`), for an arithmetic action with the same compatibility, unit, composition and
naturality properties (`IsEquivariant`), and for comparisons with the derived extension of
scalars of the coefficients with the properties of `IsCoefficientCompatible`. It involves only
the nearby cycles formed with `Ω_s`; the comparison with the nearby cycles formed with `Ω_a` is
the Library's own construction (`nearbyGenericFibreComparison` and
`NearbyGenericFibreComparisonStatement`).
`VanishingCyclesTriangleReductionStatement` is derived content: it records that the remaining
parts of `VanishingCyclesTriangleStatement` follow from it and from the comparison of `Ψ` with
`Ψ_a`, by the following argument.

- The first part of `VanishingCyclesTriangleStatement`, that the vanishing-cycles triangle is
  distinguished and has the long exact sequence of cohomology (SGA 7 XIII (1.4.2.2),
  pp. 97–98), holds for every chosen distinguished triangle and needs neither input.
- The specialization clause of `NearbyGenericFibreComparisonStatement` says that
  `Li^* K ⟶ Ψ(K) ⟶ Ψ_a(K)` is the specialization of `M_a`. So the identity of `Li^* K` and `N_K`
  form a commutative square between the first morphisms of the two triangles, and by the axioms
  of a triangulated category they extend to a morphism of triangles. Its third component serves
  as the generic-fibre comparison `Φ(K) ⟶ Φ_a(K)`; it is invertible because `N_K` is invertible
  by the clause of `NearbyGenericFibreComparisonStatement` stating, for each chart and each `K`,
  that `nearbyGenericFibreComparison Λ ι f K` is an isomorphism.
- Conjugating by these invertible morphisms of triangles, a morphism between triangles over `Ψ`
  becomes one between triangles over `Ψ_a` with the conjugated components. The maps `Φ(g)`, the
  action and the coefficient comparisons of `S` are third components of morphisms of triangles
  over `Ψ`, by the three conjuncts of `VanishingCyclesMapsStatement`. Their conjugates have the
  first two components that `IsGenericCompatible` prescribes, because `N_K` is natural in `K`
  (it is formed from natural transformations) and intertwines the actions and the coefficient
  comparisons on `Ψ` and `Ψ_a` (the Galois and coefficient clauses of
  `NearbyGenericFibreComparisonStatement`).
