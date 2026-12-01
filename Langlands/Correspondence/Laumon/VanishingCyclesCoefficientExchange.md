# The prescribed components of the proper exchange under a change of coefficients

Module `Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange`. It proves the third
part of the Library statement `Langlands.Henniart.Laumon.VanishingCyclesProperExchangeStatement`
(module `Langlands.Correspondence.Laumon.VanishingCycles`), as the two theorems
`baseChangeMap_extendScalars` and `pushforwardExchange_extendScalars`.

The part says that the two components prescribed by `IsVanishingCyclesProperExchange`, the base
change map `β` of the special-fibre square and the pushforward exchange `χ` of nearby cycles,
commute with a change of coefficients `α : Λ ⟶ Λ'`. There is no classical counterpart stated as
such: SGA 7 XIII works with one coefficient ring at a time. The identities are formal
consequences of the compatibility of derived pullbacks with extension of scalars, which the
weil-conjectures package proves, and of the cube identity of mates.

## Setting

Let `Λ ⟶ Λ'` be a morphism `α` of commutative condensed rings (`IsMonHom α`), and write `T` for
the derived extension of scalars along `α` on each scheme,
`L(Mod.extendScalars (coefficientMap α X))`. Take two charts with trait models
`M₁ = traitNearbyModel ι₁ f₁` and `M₂ = traitNearbyModel ι₂ f₂`, morphisms
`a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂` and
`a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂`, and a complex `K` on the first strict
chart with coefficients `Λ`. Write:

- `P_h = derivedUpperStarExtendScalarsIso α h : T Lh^* ≅ Lh^* T` for the comparison of the
  derived pullback along `h` with `T` (weil-conjectures);
- `ρ_h = derivedUpperStarExtendScalarsPushHom α h : T Rh_* ⟶ Rh_* T` for the comparison of the
  derived pushforward along `h` with `T`, the mate of `P_h⁻¹` along `Lh^* ⊣ Rh_*` with
  coefficients `Λ` and `Λ'`;
- `c_m = chartNearbyCyclesCoefficientMap f_m α : T Ψ_m ⟶ Ψ_m T` for the coefficient comparison
  of nearby cycles on the `m`-th chart.

## Results

- `baseChangeMap_extendScalars`: for the special-fibre square
  `sq : CommSq M₁.i a' a M₂.i`, with `β_Λ` the mate of `(pullbackSquareComparison Λ sq).hom`
  along `La^* ⊣ Ra_*` and `La'^* ⊣ Ra'_*`,

  `T(β_Λ) ≫ ρ_{a'} ≫ Ra'_*(P_{i₁}) = P_{i₂} ≫ Li₂^*(ρ_a) ≫ β_{Λ'}`

  as maps `T Li₂^* Ra_* K ⟶ Ra'_* Li₁^* T K`, with `ρ_{a'}` taken at `Li₁^* K`, `P_{i₁}` at
  `K`, `P_{i₂}` at `Ra_* K`, `ρ_a` at `K` and `β_{Λ'}` at `T K`.
- `pushforwardExchange_extendScalars`: for a morphism of models `φ : M₁.Hom M₂ a a'`, with
  `χ_Λ = φ.pushforwardExchange Λ`,

  `T(χ_Λ) ≫ ρ_{a'} ≫ Ra'_*(c₁) = c₂ ≫ Ψ₂(ρ_a) ≫ χ_{Λ'}`

  as maps `T Ψ₂(Ra_* K) ⟶ Ra'_* Ψ₁(T K)`, with `ρ_{a'}` at `Ψ₁(K)`, `c₁` at `K`, `c₂` at
  `Ra_* K`, `ρ_a` at `K` and `χ_{Λ'}` at `T K`.

## Proofs

Both identities are instances of the cube of mates `CategoryTheory.mateEquiv_app_cube`
(weil-conjectures, `WeilConjectures.CategoryTheory.Adjunction.MateCube`). Given adjunctions
`Lf ⊣ Rf`, `Lf' ⊣ Rf'`, `Mf ⊣ Sf`, `Mf' ⊣ Sf'` and natural transformations forming a cube whose
face of left adjoints commutes at every object, it gives the corresponding identity between the
mates, which form the face of right adjoints. The module proves two rearrangements of it in
arbitrary categories:

- `mateEquiv_app_cube_of_iso` takes invertible vertical faces `πg`, `πg'` and states the
  conclusion with their forward components; it follows from `mateEquiv_app_cube` applied to the
  inverses, after composing with `πg.inv`.
- `mateEquiv_app_cube_of_iso'` takes invertible faces `πr`, `πs` of left adjoints, a hypothesis
  written with their forward components, and vertical faces given componentwise by morphisms
  equal to the components of natural transformations `αg`, `αg'`; it follows from
  `mateEquiv_app_cube` applied to `πr.inv`, `πs.inv`, after rewriting the hypothesis with the
  inverses.

**Base change map.** The base change maps with coefficients `Λ` and `Λ'` are the mates of the
pullback square comparisons along `La^* ⊣ Ra_*` and `La'^* ⊣ Ra'_*`, and `ρ_a`, `ρ_{a'}` are the
mates of `P_a⁻¹`, `P_{a'}⁻¹`. The face of left adjoints is weil-conjectures'
`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso_cube` for the square `sq`, applied with
the composition coherence `derivedUpperStarExtendScalarsIsoCompCoherence` of both composites; the
identity is `mateEquiv_app_cube_of_iso` applied to it, with vertical faces `P_{i₂}` and `P_{i₁}`.

**Pushforward exchange.** The pushforward exchanges with coefficients `Λ` and `Λ'` are the mates of
the pullback exchanges `φ.pullbackExchange Λ` and `φ.pullbackExchange Λ'` along `La^* ⊣ Ra_*` and
`La'^* ⊣ Ra'_*`. The face of left adjoints is weil-conjectures'
`NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app`. It is written with the coefficient
comparison `NearbyCyclesModel.extendScalarsComparison α` of the models, which the module packages
as the private natural transformation `coeffNat α M` (`coeffNat_app`, by definition). On the chart
models, `extendScalarsComparison_traitNearbyModel` (module
`Langlands.Correspondence.Laumon.NearbyCycleCoefficientsProof`) identifies it with
`chartNearbyCyclesCoefficientMap`. The identity is `mateEquiv_app_cube_of_iso'` applied to these
data, with the faces `P_a` and `P_{a'}`.

## Lean notes

The statement is elaborated in the module `Langlands.Correspondence.Laumon.VanishingCycles`, whose
instances of the coefficient monoid and of sheafification are written differently from those of
the weil-conjectures lemmas; the two forms agree only after unfolding. Matching an abstract lemma
against the goal unfolds the projection `NatTrans.app` before comparing its arguments, which
exceeds the heartbeat limit in both the elaborator and the kernel. The module therefore writes
every component `α.app X` of the goal and of the cube hypothesis with the private definition
`natApp` (equal to `NatTrans.app` by definition, but not a projection) using the local tactics
`natApp_goal` and `natApp_at`, states the abstract lemmas with `natApp`, and closes the goal with
the local tactic `exact_aux`, which proves the instantiated lemma as an auxiliary theorem over the
local context so that the kernel checks it on its own.
