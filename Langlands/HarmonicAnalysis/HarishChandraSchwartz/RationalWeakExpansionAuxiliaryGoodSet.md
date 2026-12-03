# A square-integrable generic comparison datum on the Levi of an auxiliary cocharacter

Let `M = M_I` be the standard Levi subgroup of the simple roots `I`, `n` a normalizer point with
`n M n⁻¹ ⊆ M'` (`M'` the standard Levi subgroup of `I'`), and `θ_s` the cocharacter `ζ` of `M`
conjugated by `n`. For a cocharacter `α` whose centralizer is `M'`, the auxiliary cocharacter
`ψ_α = auxiliaryCocharacter α θ_s` has the same centralizer as `θ_s`
(`centralizer_auxiliary`), namely `s·M = n M n⁻¹`. Its parabolic subgroup is `P_s = (M' ∩ s·P)U'`
for `α = ζ'` and `P̃_s = (M' ∩ s·P)Ū'` for `α = -ζ'`.

This module carries the split center and a quotient Haar measure of `M_I(F)` to the Levi of `ψ_α`
by conjugation by `n`. Square integrability of an irreducible representation `B` of `M_I(F)`
modulo `C_M` then passes to its conjugate `ⁿB = conjugateRep … B` on the Levi of `ψ_α`, and the
generic comparison datum of the Library (`genericComparisonDataOfSquareIntegrable`, module
`ActualCommonLeviV3SquareIntegrableData`) applies to `ⁿB` between the parabolics of `θ_s` and of
`ψ_α`. Its generic locus is used in `RationalWeakExpansionAuxiliaryGoodDomain` to make both
normalized inductions of the twists of `ⁿB` irreducible on a dense open set of parameters.

The transports are derived constructions. Waldspurger works with `s·M` and the representation
`sω` directly.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`. One-based PDF page =
printed page − 234.

- I.1, printed pp. 238–241: the split center `A_M` (p. 239) and the Haar conventions (p. 240).
- III.1, printed p. 263: square integrability modulo the split center.
- IV.3, printed p. 285: the nonempty Zariski-open locus of twists with irreducible induction.
- V.1, printed pp. 288–289: the parabolics `P_s` and `P̃_s` and the representation `sω` of
  `s·M` in the definition of `c_{P'|P}(s, ω)`.
- V.3.1, printed p. 295: the normalized common-Levi comparison.

The actual split-center witness `factorCenter_isActual` and the transported quotient Haar
measure `factorCenterMeasure` are inputs to the Library construction
`genericComparisonDataOfSquareIntegrable`. The transported square-integrability proof uses
this measure on the quotient by `factorCenter`.

## Contents

Section `FactorCenter`, for a cocharacter `α` with centralizer `M'` (`hα`), writing `ψ_α` for the
auxiliary cocharacter and `e_α : Z_G(ψ_α)(F) ≃ M_I(F)`, `x ↦ n⁻¹ x n` (`conjugationEquiv`):

- `factorCenter`: the image of `C_M = rationalLeviSplitCenter I sc` under `e_α⁻¹`. It is normal
  (`factorCenter_normal`) and central (`factorCenter_le_center`). It is the image of the split
  component `sc` composed with the inverse of `factorParameterIso` (`factorCenter_eq_range`), so
  it is an actual split center of the Levi of `ψ_α` (`factorCenter_isActual`).
  `factorCenter_map` states that `e_α` maps it back onto `C_M`.
- `factorCenterQuotient_measurable`, `factorCenterQuotient_borel`: the Borel structure on the
  quotient of the Levi of `ψ_α` by `factorCenter`.
- `factorCenterMeasure`: the push-forward of a Haar measure `mq₀` on `M_I(F)/C_M` along the
  quotient isomorphism induced by `e_α⁻¹`. It is a Haar measure (`factorCenterMeasure_haar`) and
  invariant under inversion (`factorCenterMeasure_invInvariant`).
- `factorCenter_isSquareIntegrable`: if `B` is square integrable modulo `C_M` for `mq₀`, then
  `ⁿB` is square integrable modulo `factorCenter` for `factorCenterMeasure`.
- `factorGenericData`: for `B` irreducible and square integrable modulo `C_M`, the generic
  comparison datum `genericComparisonDataOfSquareIntegrable` for `ⁿB`, between the parabolics of
  `θ_s` and of `ψ_α`, with the quotient measures normalized at the compact open subgroup `K`.

## Proofs

`factorCenter_eq_range` rewrites both sides as images of the points of `sc` and compares the two
point maps with `factorParameterIso_points`. Inversion invariance holds because the quotient
measure is right invariant: the Levi of `ψ_α` is unimodular
(`DynamicOppositeHermitianAdjunctionProof.levi_modularCharacter_eq_one`) and `factorCenter` is
closed and central (`Haar.centralSubgroupQuotient_isMulRightInvariant`). Square integrability is
transported by `isSquareIntegrableModCentralSubgroup_comp_iff`, after checking that the measure
maps back to `mq₀`. `factorGenericData` applies `genericComparisonDataOfSquareIntegrable`, with
irreducibility of `ⁿB` from `isIrreducible_comp_continuousMulEquiv_iff`.
