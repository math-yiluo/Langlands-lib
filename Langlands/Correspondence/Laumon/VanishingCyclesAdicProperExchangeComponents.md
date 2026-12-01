# The prescribed components of the ℓ-adic proper exchange of vanishing cycles are invertible

Module `Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.NoetherianProperBaseChange`,
`Langlands.Correspondence.Laumon.StrictChartNoetherian` and
`Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeConsequences`. It uses no
unproved statement.

## Notation

`ℓ` is a prime, and `L`, `E` are finite extensions of `ℚ_ℓ` in `ℚ̄_ℓ`
(`PadicAlgCl.FiniteIntermediateField ℓ`). The coefficient rings are `𝒪_L`
(`Profinite.padicIntegersRingObj ℓ L.1`) and `ℚ̄_ℓ` (`Profinite.padicAlgClRingObj ℓ`). For
`K₀` with `𝒪_L`-coefficients, `ℚ̄_ℓ ⊗ (L ⊗ K₀)` is its image under the derived extensions of
scalars along `padicIntegersRingObjToContinuousMapRingObj ℓ L : 𝒪_L ⟶ L` and
`Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L : L ⟶ ℚ̄_ℓ`. `β` and `χ` are as in
`Langlands/Correspondence/Laumon/VanishingCyclesProperExchangeConsequences.md`: the mate of the
pullback square comparison of the special-fibre square `hi.toCommSq` (the base change map
`Li₂^* Ra_* ⟶ Ra'_* Li₁^*`), and the pushforward exchange `φ.pushforwardExchange` of nearby
cycles.

## Statements

Two lemmas on single squares. Let `sq : g' ≫ p = p' ≫ g` be a commutative square of schemes.

- `mateEquivAppIsIso_pullbackSquareComparison_padicIntegers`: if `baseChangeMap 𝒪_E sq` is
  invertible at `K`, then `MateEquivAppIsIso` holds for the mate of
  `(pullbackSquareComparison 𝒪_E sq).hom` at `K`.
- `mateEquivAppIsIso_pullbackSquareComparison_padicAlgCl`: the same with coefficients `ℚ̄_ℓ`.

The three main statements share the hypotheses of `VanishingCyclesAdicProperExchangeStatement`:

- `R^nr = endStrictRing k` is a discrete valuation ring;
- the strict charts `strictChart ι₁ f₁` and `strictChart ι₂ f₂` are locally of finite type and
  quasi-compact over the strict target trait;
- `a` is proper, `φ` is a morphism of the nearby-cycles models over `a` and `a'` with
  `φ.total = a`;
- the special-fibre square `hi` and the generic square `hε` are cartesian.

Under these hypotheses:

- `isIso_properExchange_components_padicIntegers`: for every bounded constructible complex `K`
  with `𝒪_L`-coefficients, `β` and `χ` with coefficients `𝒪_L` are invertible at `K`.
- `isIso_properExchange_components_padicAlgCl_rationalization`: for every bounded constructible
  `𝒪_L`-complex `K₀` and every `K` with an isomorphism `ℚ̄_ℓ ⊗ (L ⊗ K₀) ≅ K`, `β` and `χ` with
  coefficients `ℚ̄_ℓ` are invertible at `K`.
- `isIso_properExchange_components_padicAlgCl`: for every bounded constructible complex `K` with
  `ℚ̄_ℓ`-coefficients, `β` and `χ` with coefficients `ℚ̄_ℓ` are invertible at `K`.

## Proofs

The two lemmas on squares are
`mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap` at the concrete coefficient
rings.

For the main statements, the module makes the four theorems of
`Langlands.Correspondence.Laumon.StrictChartNoetherian` local instances. The two strict charts,
their special fibres, and the total spaces and geometric generic fibres of their models are then
noetherian. `IsProper φ.total` and the cartesian square of special fibres for `φ.total` follow
from `φ.total = a`. The generic inclusion of a chart model is quasi-compact and quasi-separated
(instance search, as in `VanishingCycles.md`).

- `isIso_properExchange_components_padicIntegers`. `β`:
  `isIso_baseChangeMap_app_of_isProper_of_boundedConstructible` for `hi`, transferred to the mate
  by `mateEquivAppIsIso_pullbackSquareComparison_padicIntegers`. `χ`:
  `NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_boundedConstructible`.
- `isIso_properExchange_components_padicAlgCl_rationalization`. The same with
  `isIso_baseChangeMap_app_padicAlgCl_rationalization_of_isProper` and
  `NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_padicAlgCl_rationalization`.
- `isIso_properExchange_components_padicAlgCl`. Choose an integral model `K₀` of `K` over some `L`
  with weil-conjectures' `exists_padicAlgCl_iso_integralModel_obj` (the strict chart is
  noetherian), and apply the previous statement.

These theorems are proved in
`Langlands.Correspondence.Laumon.NoetherianProperBaseChange`.

## Elaboration

The instance settings are those of
`Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeConsequences`. The lemma
`mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap` is stated for a general
coefficient ring `Λ`. Instantiated at `𝒪_E` or `ℚ̄_ℓ`, its instance proofs have types that
mention `AddCommGrpCat` where the concrete statements mention `Ab`. Its input and output are
therefore converted with `cast_proofs`. The invertibility of `β` passes through the intermediate
form `MateEquivAppIsIso`.

## Provenance

These are the proper base change theorem (SGA 4½, *Arcata*, IV) and its consequence for nearby
cycles, SGA 7 XIII (2.1.7.1), p. 101, applied to the strict charts. For each declaration,
`#print axioms` reports `[propext, Classical.choice, Quot.sound]`.
