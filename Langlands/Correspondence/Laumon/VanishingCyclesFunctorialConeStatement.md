# Functorial cones of specialization on the strict charts

The module `Langlands.Correspondence.Laumon.VanishingCyclesFunctorialConeStatement` defines the
data of functorial cones of the specialization maps on a strict chart together with an
arithmetic action and coefficient comparisons on them, the relations these maps should satisfy,
and two propositions: the existence of such data on every strict chart, and the implication from
it to `VanishingCyclesMapsStatement` of
`Langlands.Correspondence.Laumon.VanishingCyclesTriangleReductionStatement`. It states the two
propositions and does not prove them.

## Notation

As in `Langlands.Correspondence.Laumon.VanishingCycles`: for a chart `f : X ⟶ Spec A` with
`ι : A →+* endStrictRing k`, `X^nr = strictChart ι f`, `i` is the inclusion of the special fibre
`strictChartSpecial ι f`, `Ψ` the nearby cycles formed with the separable closure `Ω_s` of the
generic field (`(traitNearbyModel ι f).nearbyCycles Λ`), and `Li^* K ⟶ Ψ(K)` the specialization
map `chartSpecialization Λ f K`. `Φ(K)` is the third vertex of the chosen distinguished triangle
`Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` (`chartVanishingTriangle`). For a complex `B` on `X`,
`B^nr = strictChartPullback Λ ι f B`; for `σ` in the Galois group of `Ω_s` with
`(strictRingGalois σ).comp ι = ι`, `s_σ = strictChartSpecialGalois f σ hσ` is the induced
automorphism of the special fibre. For a coefficient change `a : Λ ⟶ Λ'` of commutative
condensed rings, `T_a` is the derived extension of scalars
`L(Mod.extendScalars (coefficientMap a _))`.

## Definitions

- `chartSpecializationNatTrans Λ f : Li^* ⟶ Ψ` is the specialization map as a natural
  transformation of functors on the derived category of `X^nr`; its naturality is the Library's
  `chartSpecialization_naturality`.
- `VanishingCyclesConeSystem ι f` (data only) consists of
  - `cone Λ`: for every coefficient ring `Λ`, a functorial cone (`FunctorialCone` of
    `Langlands.CategoryTheory.FunctorialCone`) of `chartSpecializationNatTrans Λ f`, that is, a
    functor `Φ'` with natural transformations `Ψ ⟶ Φ'` and `Φ' ⟶ Li^*[1]` such that every
    triangle `Li^* K ⟶ Ψ(K) ⟶ Φ'(K) ⟶ Li^* K[1]` is distinguished;
  - `act Λ B σ hσ : L(s_σ)^* Φ'(B^nr) ⟶ Φ'(B^nr)` for every complex `B` on `X`;
  - `coeff a K : T_a Φ'(K) ⟶ Φ'_{Λ'}(T_a K)` for every coefficient change `a : Λ ⟶ Λ'`.
- `VanishingCyclesConeSystem.IsEquivariant S` is the conjunction of four clauses:
  1. for each `B` and `σ`, `S.act Λ B σ hσ` is the third component of a morphism of triangles
     from `L(s_σ)^*` applied to the cone triangle of `B^nr` to that triangle, whose first two
     components are `specialFibreAction Λ f B σ hσ` and `nearbyCyclesAction Λ f B σ hσ`;
  2. for every proof `h1` that `1` fixes `ι`, there is `e : s_1 = 𝟙` such that the action of `1`
     is `eqToHom` of `e` followed by `leftDerivedUpperStarId`, i.e. `L(s_1)^* = L(𝟙)^* ≅ 𝟭`;
  3. for all `σ`, `σ'` and every `τ` with `τ = σ * σ'`, there is `e : s_σ ≫ s_σ' = s_τ` such that
     the action of `τ` is `(leftDerivedUpperStarCompOfEq Λ e).hom` at `Φ'(B^nr)`, followed by
     `L(s_σ)^*` of the action of `σ'`, followed by the action of `σ`;
  4. the action is natural in `B`: for `g : B ⟶ B'` it commutes with `Φ'` applied to the
     pullback `L(strictChartProjection ι f)^* g`.

  Clause 3 quantifies over every `τ` equal to `σ * σ'` rather than writing `σ * σ'` itself; the
  two forms are equivalent (substitute `τ := σ * σ'`, or rewrite along `τ = σ * σ'`).
  Clauses 1–3 are the three conditions of `IsVanishingCyclesAction` of
  `Langlands.Correspondence.Laumon.VanishingCycles`, and clause 4 is the naturality clause of
  `VanishingCyclesMaps.IsEquivariant`, written for the third vertices `Φ'` of the functorial
  cones instead of the chosen `Φ`.
- `VanishingCyclesConeSystem.IsCoefficientCompatible S` is the conjunction of four clauses:
  1. `S.coeff a K` is the third component of a morphism of triangles from `T_a` applied to the
     cone triangle of `K` to the cone triangle of `T_a K`, whose first two components are the
     pullback isomorphism `derivedUpperStarExtendScalarsIso a i` at `K` and the coefficient
     comparison of nearby cycles `chartNearbyCyclesCoefficientMap f a K`;
  2. `S.coeff a K` is natural in `K`;
  3. it intertwines the actions on `Φ'(B^nr)` and `Φ'_{Λ'}((T_a B)^nr)`, up to the isomorphisms
     `derivedUpperStarExtendScalarsIso` of `s_σ` and of the projection
     `strictChartProjection ι f`;
  4. it is transitive: for `a ≫ b = c`, `coeff c` followed by `Φ'` of `coefficientChangeCompIso`
     on `X^nr` equals `coefficientChangeCompIso` on the special fibre, followed by `T_b` of
     `coeff a`, followed by `coeff b`.

  These are the clauses of `VanishingCyclesMaps.IsCoefficientCompatible` written for `Φ'`,
  except the invertibility clause, which is not assumed: for `Φ` it follows from clause 1 (see
  below).

## The propositions

- `VanishingCyclesFunctorialConeStatement`: for every field `k`, ring `A`, map
  `ι : A →+* endStrictRing k`, scheme `X` and chart `f : X ⟶ Spec A`, there is
  `S : VanishingCyclesConeSystem ι f` with `S.IsEquivariant` and `S.IsCoefficientCompatible`.
- `VanishingCyclesMapsReductionStatement`: `VanishingCyclesFunctorialConeStatement` implies
  `VanishingCyclesMapsStatement`, both in the same universe `u`.

## Why the implication holds

`VanishingCyclesMapsReductionStatement` is derived content; the argument is the following.
For each `Λ` the chosen triangles `chartVanishingTriangle Λ f K` are a family of distinguished
triangles on the components of `chartSpecializationNatTrans Λ f`, so the comparison
isomorphisms `Φ(K) ≅ Φ'(K)` of `Langlands.CategoryTheory.FunctorialCone` (isomorphisms of
triangles that are the identity on `Li^* K` and `Ψ(K)`) carry the maps of `S` to maps between the
chosen vanishing cycles: `Φ(g)` is `Φ'(g)` conjugated by them (`FunctorialCone.transportMap`),
and the action and the coefficient comparisons are conjugated after applying `L(s_σ)^*` and
`T_a` (`FunctorialCone.transportHom`). The comparison isomorphisms cancel in composites, so the
conjugated maps satisfy every relation of `IsEquivariant` and `IsCoefficientCompatible` that the
maps of `S` satisfy, and the morphisms of triangles of clause 1 of each are conjugated to
morphisms of the chosen triangles with the same first two components. The maps `Φ(g)` are
functorial and compatible with the triangles because `Φ'` is a functor and, for each `g`,
`(Li^* g, Ψ(g), Φ'(g))` is a morphism of the triangles of the functorial cone. Finally, the conjugated coefficient
comparison is invertible when `chartNearbyCyclesCoefficientMap f a K` is: the pullback
isomorphism is invertible, so in the morphism of distinguished triangles of clause 1 two
components are invertible and hence so is the third. The generic-fibre comparisons of
`VanishingCyclesMaps` play no role in the three conjuncts of `VanishingCyclesMapsStatement`.

## Provenance

In SGA 7 XIII, (1.4.2), pp. 97–98, Deligne forms the cone of a map of complexes of equivariant
sheaves of modules over a fixed coefficient ring, after replacing the map degreewise by a split
injection (the sum of the target with the cone of the source), and obtains a distinguished
triangle; in §2.1.1–2.1.2, pp. 98–99, this is applied to the specialization map to the nearby
cycles. The cone is formed from equivariant complexes, before the construction is passed to
the derived category, and carries the Galois actions of the two complexes. This motivates
`VanishingCyclesFunctorialConeStatement`, but the proposition is a premise for the Library's
setting and is not contained in the cited source: it asks, on the pro-étale site with condensed
coefficients and for all coefficient rings at once, for a functorial cone of the specialization
map on the derived category of `X^nr`, with an action of the Galois elements fixing `ι` and
comparisons with the derived extension of scalars satisfying the relations above.
`VanishingCyclesMapsReductionStatement` is derived content, justified by the argument above.
