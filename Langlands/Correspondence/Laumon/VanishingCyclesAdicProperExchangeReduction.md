# Proper exchange of vanishing cycles with ℓ-adic coefficients, from arbitrary coefficients

Module `Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReduction`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents` and the statement
module `Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReductionStatement`.

## Main theorem

`vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange`:
```
theorem vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange
    (h : VanishingCyclesProperExchangeStatement.{u}) :
    VanishingCyclesAdicProperExchangeStatement.{u}
```
The theorem `vanishingCyclesAdicProperExchangeReduction` restates it as a proof of the Library
statement `VanishingCyclesAdicProperExchangeReductionStatement.{u}`, which is this implication.
Both statements are Library definitions in `Langlands.Correspondence.Laumon.VanishingCycles`,
described in `Langlands/Correspondence/Laumon/VanishingCycles.md`. The first is the proper
exchange of vanishing cycles on strict charts for an arbitrary commutative condensed coefficient
ring. The second is the proper exchange with integral and rational `ℓ`-adic coefficients. This
module proves the implication. It does not prove `VanishingCyclesProperExchangeStatement`. Of
that statement, only parts 1 and 4 are used.

The second statement has a hypothesis `ringChar k ≠ ℓ`, which the proof does not use. Its first
part has a hypothesis that the `𝒪_L`-complex `K` is derived complete
(`derivedCompleteIntegers`), which the proof does not use either: a bounded constructible
`𝒪_L`-complex on a noetherian scheme is derived complete
(`ProEtale.derivedCompleteIntegers_of_boundedConstructible`).

## The three parts

The three parts share the hypotheses of `VanishingCyclesAdicProperExchangeStatement`: `R^nr` is
a discrete valuation ring; the strict charts are locally of finite type and quasi-compact over
the strict target trait; `a` is proper; `φ.total = a`; the special-fibre square `hi` and the
generic square `hε` are cartesian. Each part takes `h` as a hypothesis. `β` and `χ` are the base
change map of `hi` and the pushforward exchange of nearby cycles, as in
`Langlands/Correspondence/Laumon/VanishingCyclesProperExchangeConsequences.md`.

1. `exists_vanishingTriangle_properExchange_padicIntegers`. For every finite extension `L` of
   `ℚ_ℓ` in `ℚ̄_ℓ` and every bounded constructible complex `K` with `𝒪_L`-coefficients on
   `X₁^nr`, there is a morphism `θ` from the vanishing-cycles triangle of `Ra_* K` to `Ra'_*` of
   that of `K`, with `θ.hom₁ = β`, `θ.hom₂ = χ`, and all three components invertible.
2. `exists_vanishingTriangle_properExchange_padicAlgCl`. The same for every bounded constructible
   complex `K` with `ℚ̄_ℓ`-coefficients.
3. `exists_vanishingTriangle_properExchange_ladicCoefficientChange`. Let `S₁`, `S₂` be systems of
   maps on the vanishing cycles of the two charts (`VanishingCyclesMaps.IsSystem`), `K` a bounded
   constructible `𝒪_L`-complex, and `θ` a proper exchange of triangles at `K`
   (`IsVanishingCyclesProperExchange`). Then:
   - for every `n`, there is a proper exchange `θₙ` with coefficients `𝒪_L ⧸ ℓⁿ` at the
     reduction of `K`, whose third component corresponds to `θ.hom₃` for the reduction
     `Profinite.padicIntegersRingObjToIntegersModPow ℓ L.1 n`
     (`IsProperExchangeCoefficientCompatible`);
   - there is a proper exchange `θ_L` with coefficients `L` at `L ⊗ K`, whose third component
     corresponds to `θ.hom₃` for `padicIntegersRingObjToContinuousMapRingObj ℓ L`, and a proper
     exchange `θ_E` with coefficients `ℚ̄_ℓ` at `ladicRationalization ℓ L K`, whose third
     component corresponds to `θ_L.hom₃` for `Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L`,
     with all three components of `θ_E` invertible.

The main theorem introduces the hypotheses of `VanishingCyclesAdicProperExchangeStatement` and
applies the three parts.

## Proofs

Part 1. `isIso_properExchange_components_padicIntegers`
(`Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents`) gives the
invertibility of `β` and `χ` at `K`. Then `exists_vanishingTriangle_properExchange_of_isIso`
(`Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeConsequences`), which uses part 1
of `h`, gives `θ`.

Part 2. The same, with `isIso_properExchange_components_padicAlgCl`.

Part 3. Let `K` be bounded below in degrees `≥ n₀` (first clause of `boundedConstructible`). Then
`Ra_* K` and `Lε₂^* Ra_* K` are bounded below in degrees `≥ n₀`
(`Functor.isGE_rightDerivedFunctor_obj`, `isGE_leftDerivedUpperStar_obj`). So are
`L ⊗ K` (`isGE_leftDerivedFunctor_extendScalars_obj`), `Ra_*` of it, and `Lε₂^*` of that.

- Reductions modulo `ℓⁿ`. Apply part 4 of `h`, through
  `exists_vanishingTriangle_properExchange_coefficientChange`, to `α = 𝒪_L ⟶ 𝒪_L ⧸ ℓⁿ`. Its two
  hypotheses: the direct-image comparison `ρ_a` of `α` is invertible at every complex, and so is
  the one along the generic inclusion `j₂` of the second chart
  (`isIso_derivedUpperStarExtendScalarsPushHom_integersModPow`,
  `Langlands.Correspondence.Laumon.ExtendScalarsPushComparison`). The coefficient comparison of
  the nearby cycles of `Ra_* K` is then invertible by
  `isIso_chartNearbyCyclesCoefficientMap_of_isIso`.
- Rationalization. Apply `exists_vanishingTriangle_properExchange_coefficientChange₂` to
  `α = 𝒪_L ⟶ L` and `β = L ⟶ ℚ̄_ℓ`. The comparisons `ρ_a` and `ρ_{j₂}` are invertible at the
  bounded below complexes above, for `α` by
  `isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE` and for `β` by
  `isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`
  (same module, for quasi-compact quasi-separated `a` and `j₂`). The coefficient comparisons of
  nearby cycles follow by `isIso_chartNearbyCyclesCoefficientMap_of_isIso`. `β` and `χ` with
  coefficients `ℚ̄_ℓ` at `T_β T_α K = ladicRationalization ℓ L K` are invertible by
  `isIso_properExchange_components_padicAlgCl_rationalization`, applied with `K₀ = K` and the
  identity isomorphism.

The Library description of `VanishingCyclesAdicProperExchangeStatement` sketches a route through
`VanishingCyclesFiniteProperExchangeStatement` and the nearby-cycles coefficient statements
(`NearbyCyclesReductionStatement`, `NearbyCyclesRationalizationStatement`,
`NearbyCyclesIntegralModelStatement`). The proof here does not use them. The invertibility of
`β` and `χ` comes directly from proper base change for complete integral and rational
coefficients (`Langlands.Correspondence.Laumon.NoetherianProperBaseChange`). The coefficient
comparisons come from the comparisons of direct images proved in
`Langlands.Correspondence.Laumon.ExtendScalarsPushComparison`.

## Elaboration

The instance settings are those of
`Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeConsequences`, with the four
noetherianity theorems of `Langlands.Correspondence.Laumon.StrictChartNoetherian` as local
instances. Each input passed to a lemma stated elsewhere is converted with `(by cast_proofs _)`,
and each output with `cast_proofs`. This applies to the lemmas for general `Λ`, to
`VanishingCyclesProperExchangeStatement`, and to `VanishingCyclesAdicProperExchangeStatement`
itself. The reason is the one explained in
`Langlands/Correspondence/Laumon/VanishingCyclesProperExchangeConsequences.md`: these terms
differ from the local ones in many instance proofs, and the kernel does not finish comparing them
otherwise. `cast_proofs` only handles differing proofs that are closed terms. So in the main
theorem the statement for the reductions, `∀ n, …`, is converted one `n` at a time, after
introducing `n`, because its instance proofs mention `n`. The integral part needs `maxHeartbeats
3200000`, the coefficient-change part and the main theorem `1600000`. A full check of the module
takes about fifteen minutes.

## Provenance

`VanishingCyclesAdicProperExchangeStatement` is the passage, for the proper exchange of vanishing
cycles (SGA 7 XIII (2.1.7.1), p. 101), from finite coefficients to integral and rational
`ℓ`-adic coefficients. Its Library description gives the sources. The proof assembles Library
modules and theorems of weil-conjectures at commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
`#print axioms vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange` reports
`[propext, Classical.choice, Quot.sound]`.
