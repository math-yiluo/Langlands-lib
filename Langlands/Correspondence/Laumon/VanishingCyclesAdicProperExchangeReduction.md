# Proper exchange of vanishing cycles with ℓ-adic coefficients, from arbitrary coefficients

Module `Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReduction`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents`, the statement
module `Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReductionStatement`,
and `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeCoefficientChange`.

## Main theorem

`vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange`:
```
theorem vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange
    (h : VanishingCyclesProperExchangeStatement.{u}) :
    VanishingCyclesAdicProperExchangeStatement.{u}
```
The theorem `vanishingCyclesAdicProperExchangeReduction` restates it as a proof of the Library
statement `VanishingCyclesAdicProperExchangeReductionStatement.{u}`, which is this implication.
The two proper-exchange propositions are Library definitions in
`Langlands.Correspondence.Laumon.VanishingCycles`,
described in `Langlands/Correspondence/Laumon/VanishingCycles.md`. The first is the proper
exchange of vanishing cycles on strict charts for an arbitrary commutative condensed coefficient
ring. The second is the proper exchange with integral and rational `ℓ`-adic coefficients. This
proof uses parts 1 and 4 of `VanishingCyclesProperExchangeStatement`.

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

Part 3 uses the coefficient-change criteria of `VanishingCyclesProperExchangeCoefficientChange`.

- For reductions modulo `ℓⁿ`, the natural transformations `ρ_a` and `ρ_{j₂}` for direct image
  with `α = 𝒪_L ⟶ 𝒪_L ⧸ ℓⁿ` are invertible by
  `isIso_derivedUpperStarExtendScalarsPushHom_integersModPow`.
  `hasProperExchangeCoefficientChange_of_isIso` applies part 4 of `h`.
- For rationalization, a lower cohomological bound for `K` comes from `boundedConstructible`.
  The bound is preserved by extension of scalars to `L`
  (`isGE_leftDerivedFunctor_extendScalars_obj`) and by `Lε₂^* Ra_*` at each ring
  (`isGE_genericPullPush`). The comparisons `ρ_a` and `ρ_{j₂}` are invertible at these bounded
  below complexes. The lemma for `α = 𝒪_L ⟶ L` is
  `isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE`. The lemma for
  `β = L ⟶ ℚ̄_ℓ` is
  `isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`
  (for quasi-compact quasi-separated `a` and `j₂`). The first and second components of the
  exchange at the rationalized complex are invertible by
  `isIso_properExchange_components_padicAlgCl_rationalization`, applied to the identity
  isomorphism of that complex. `hasProperExchangeCoefficientChange₂_of_isIso_app` combines the
  comparisons to give the successive compatible exchanges and componentwise invertibility at
  `ℚ̄_ℓ`.

The conclusion of part 3 expands the two coefficient-change propositions. The proof uses proof
irrelevance to identify the resulting comparisons when instance proofs differ.

The Library description of `VanishingCyclesAdicProperExchangeStatement` sketches a route through
`VanishingCyclesFiniteProperExchangeStatement` and the nearby-cycles coefficient statements
(`NearbyCyclesReductionStatement`, `NearbyCyclesRationalizationStatement`,
`NearbyCyclesIntegralModelStatement`). The proof here does not use them. The invertibility of
`β` and `χ` comes directly from proper base change for complete integral and rational
coefficients (`Langlands.Correspondence.Laumon.NoetherianProperBaseChange`). The coefficient
comparisons come from the comparisons of direct images proved in
`Langlands.Correspondence.Laumon.ExtendScalarsPushComparison`.

## Provenance

`VanishingCyclesAdicProperExchangeStatement` is the passage, for the proper exchange of vanishing
cycles (SGA 7 XIII (2.1.7.1), p. 101), from finite coefficients to integral and rational
`ℓ`-adic coefficients. Its Library description gives the sources. The proof assembles Library
modules and theorems of weil-conjectures at commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
`#print axioms vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange` reports
`[propext, Classical.choice, Quot.sound]`.
