# Restriction of the group gives morphisms of equivariant sites: proof

The module `Langlands.Geometry.Analytic.RestrictionSiteMorphismProof` proves

```lean
theorem restrictionSiteMorphism :
    RestrictionSiteMorphismStatement.{u, v, z, z'}
```

in the namespace `Langlands.Analytic.SaturatedAtlasPresentation`. Its type is
the statement `RestrictionSiteMorphismStatement` of the module
`Langlands.Geometry.Analytic.RestrictionSiteMorphismStatement`.
[Target statement](RestrictionSiteMorphismStatement.md)

## What is proved

Let `K : Type u` be a complete ultrametric normed field, `G : Type z` and
`H : Type z'` groups with topologies, `f : H →ₜ* G` a continuous
homomorphism and `X : GSpace.{u, v, v} K G` a `G`-space. Then:

1. `EquivariantQuasiEtaleSite.res f : Qét(X(G)) ⥤ Qét(X(H))` is
   representably flat, and it is continuous from
   `equivariantQuasiEtaleTopology X` to
   `equivariantQuasiEtaleTopology ((GSpace.res f).obj X)`;
2. `EquivariantEtaleSite.res f : Ét(X(G)) ⥤ Ét(X(H))` is representably
   flat, and it is continuous from `equivariantEtaleTopology X` to
   `equivariantEtaleTopology ((GSpace.res f).obj X)`.

So the morphism of analytic spaces with operators `X(H) → X(G)` given by `f`
and the identity of `X` induces morphisms of sites `X(H)_qét → X(G)_qét` and
`X(H)_ét → X(G)_ét`, a morphism of sites being rendered as a continuous and
representably flat functor in the opposite direction. The universes `u`
(field), `v` (spaces and atlas indices), `z` and `z'` (the two groups) are
independent. The theorem depends on the axioms `propext`, `Classical.choice`
and `Quot.sound` only.

## The proof

The proof is one term that assembles published results of the Library:

```lean
restrictionSiteMorphism_of_equivariantPullbacks equivariantQuasiEtalePullbacks
  (equivariantEtalePullbacks_of_localizedPullback
    (fun _ _ _ _ => localizedEtalePullbackBaseChange)
    (fun K _ _ _ => AffinoidAtlasPresentation.StrongHom.etaleRightCancellation K))
```

- `restrictionSiteMorphism_of_equivariantPullbacks` (module
  `RestrictionSiteMorphismReduction`) derives the statement from
  `EquivariantQuasiEtalePullbacksStatement` and
  `EquivariantEtalePullbacksStatement`: every cospan in `Qét(X(G))`, resp.
  `Ét(X(G))`, is completed by a square of the site whose underlying square
  of analytic spaces is a pullback. With these fibre products and the
  terminal object `X` itself, the site has finite limits; restriction keeps
  the underlying analytic spaces and morphisms, so it preserves these
  limits and is representably flat. Continuity then reduces to preservation
  of covering families, which restriction has by
  `EquivariantQuasiEtaleSite.map_res_mem_equivariantQuasiEtalePrecoverage_iff`
  and its étale analogue.
  [Reduction](RestrictionSiteMorphismReduction.md)
- `equivariantQuasiEtalePullbacks` (module
  `EquivariantQuasiEtalePullbacksProof`) proves
  `EquivariantQuasiEtalePullbacksStatement`: the fibre product of a cospan in
  `Qét(X(G))` is the analytic fibre product with the diagonal action of `G`.
  [Quasi-étale fibre products](EquivariantQuasiEtalePullbacksProof.md)
- `equivariantEtalePullbacks_of_localizedPullback` (module
  `EquivariantSitePullbacksReduction`) proves
  `EquivariantEtalePullbacksStatement` from two premises, supplied here for
  every complete ultrametric normed field:
  - `LocalizedEtalePullbackStatement`, proved by
    `localizedEtalePullbackBaseChange` (module `LocalizedEtalePullbackProof`):
    pullbacks along étale morphisms exist in the localized analytic category,
    and the base-changed projection is étale;
  - `AffinoidAtlasPresentation.StrongHom.EtaleRightCancellationStatement`,
    proved by `AffinoidAtlasPresentation.StrongHom.etaleRightCancellation`
    (module `FullRecognitionEtaleRightCancellationProof`): for composable
    strong maps `f` and `g` of saturated atlas presentations, if `g` and
    `f ≫ g` are étale, then so is `f`. Transported to the localized
    category, it shows that the analytic map underlying an arrow
    `U₁ → U₃` of `Ét(X(G))` is étale, because `U₁ → X` and `U₃ → X` are.
    Its base change along `U₂ → U₃` is then étale, and so is the structure
    map of the fibre product to `X`, a composite of étale maps.

  [Étale fibre products](EquivariantSitePullbacksReduction.md),
  [étale base change](LocalizedEtalePullbackProof.md),
  [étale right cancellation](FullRecognitionEtaleRightCancellationProof.md)

The two fibre-product theorems are used for the group `G` only; the group
`H` enters only through the restriction functors.

## Source

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces* (unfinished
manuscript, 1995–1996), registered as
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
§1.2, printed p.3: every morphism `X′(G′) → X(G)` of analytic spaces with
operators gives morphisms of sites `X′(G′)_qét → X(G)_qét` and
`X′(G′)_ét → X(G)_ét` "in the evident way". The theorem covers the morphisms
`X(H) → X(G)` given by a continuous homomorphism `f : H → G` and the
identity of `X`, among them the morphisms `a : X(G_d) → X(G)` and
`b : X → X(G)` of Berkovich's Example 1.1.3. The manuscript gives no proof;
the route above, through fibre products computed on underlying analytic
spaces, is the Library's.
