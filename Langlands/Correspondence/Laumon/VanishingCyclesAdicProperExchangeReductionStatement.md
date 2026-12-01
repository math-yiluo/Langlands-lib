# Reduction of the ℓ-adic proper exchange of vanishing cycles

Module `Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReductionStatement`,
namespace `Langlands.Henniart.Laumon`. It imports only
`Langlands.Correspondence.Laumon.VanishingCycles`.

## Statement

`VanishingCyclesAdicProperExchangeReductionStatement.{u}` is a Prop-valued definition asserting
the implication

```text
VanishingCyclesProperExchangeStatement.{u} →
  VanishingCyclesAdicProperExchangeStatement.{u}
```

in every universe `u`. Both sides are the unchanged Library statements of
`Langlands.Correspondence.Laumon.VanishingCycles`, described in
`Langlands/Correspondence/Laumon/VanishingCycles.md`, sections "Proper exchanges of triangles"
and "Statements".

- The antecedent is the proper exchange of the vanishing-cycles triangles on strict charts for
  every commutative condensed coefficient ring `Λ`. It has four parts: a morphism of triangles
  from the triangle of `Ra_* K` to `Ra'_*` of the triangle of `K` whose first two components
  are the base change map `β` and the pushforward exchange `χ`, with invertible third component
  when `β` and `χ` are invertible; the same for pointed local restriction; two coefficient
  identities for `β` and `χ`; and the transport of such a morphism of triangles along a
  coefficient change `α : Λ ⟶ Λ'`.
- The consequent is the proper exchange for `ℓ`-adic coefficients: morphisms of triangles with
  all three components invertible at derived complete bounded constructible `𝒪_L`-complexes
  and at bounded constructible `ℚ̄_ℓ`-complexes, and the reductions modulo `ℓⁿ` and the
  rationalizations to `L` and `ℚ̄_ℓ` of an integral exchange of triangles.

## Origin

This is an internal reduction statement. It isolates the passage from arbitrary coefficients to
`ℓ`-adic coefficients from the proof of the antecedent. The intended proof needs no other
Library statement as input:

- The morphisms of triangles and the invertibility of their third components come from parts 1
  and 4 of the antecedent.
- At the integral level, `β` is invertible by proper base change for derived complete complexes
  (weil-conjectures' `isIso_baseChangeMap_app_of_isProper_of_isDerivedAdicComplete`), and `χ`
  is invertible once the base change maps of the special-fibre and generic squares of the model
  morphism are invertible (`NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isIso_baseChangeMap`).
- At the rational level, a bounded constructible `ℚ̄_ℓ`-complex on a noetherian scheme comes from
  a bounded constructible `𝒪_L`-complex (`exists_padicAlgCl_iso_integralModel_obj`). The
  invertibility of the base change maps then passes from the integral model to `ℚ̄_ℓ`
  (`isIso_baseChangeMap_app_padicAlgCl_of_isIso_integral`).

The strict charts are noetherian under the hypotheses of the consequent, so this applies to
them.

This route differs from the one sketched in `Langlands/Correspondence/Laumon/VanishingCycles.md`.
That sketch passes through `VanishingCyclesFiniteProperExchangeStatement` and the nearby-cycles
coefficient statements `NearbyCyclesReductionStatement`, `NearbyCyclesRationalizationStatement`
and `NearbyCyclesIntegralModelStatement`; the implication stated here has none of them as a
hypothesis. The proper exchange itself is SGA 7 XIII (2.1.7.1), p. 101, for torsion
coefficients. The passage from finite to `ℓ`-adic coefficients is described in the design note
`notes/henniart/laumon-local-fourier-weil-conjectures-design.md`, §4.4.

This module only states the implication. It proves neither the implication nor the antecedent,
and it asserts no unconditional `ℓ`-adic proper exchange.
