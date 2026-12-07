# Real representations from actions of the signed norm-one Harris group

Let `G` be the real points of the Harris similitude group with multiplier `ν`. Let
`G₁ = normOne σ` be the subgroup where `ν² = 1`, so the multiplier on `G₁` is `±1`. The
module `Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRepresentation` builds a
`RealRepresentation` of `G` from a Hilbert action of `G₁`. It does this through
`NormOneRealRepresentation.extend`, which differentiates along the positive-multiplier
chart `harrisNormOneGroupChart` and so requires the rank hypothesis
`3 ≤ n ∨ ∃ i, i ≠ C.distinguished`. This module gives the same construction without that
hypothesis. The Lie derivative is asked for only along the exponential curves
`normOnePointsExp D C X` of the kernel `𝔲₀` of the Lie multiplier. That covers the case
of rank two with a single real place, where `G₁` also contains elements of multiplier
`-1`.

The construction itself is the one of `NormOneRealRepresentation.extend`. The group
`G = Z · G₁` acts by `extendNormOneAction σ χ π`, where `Z` is the centre of `G`. The
Harish-Chandra module of the compact part is the given one, transported along the equality
of finite parts `finitePart_extendNormOneAction`. The Lie action is
`extendNormOneLieAction D C s ξ`, which is the norm-one Lie action `ξ` plus `s / 2` times
the multiplier, where `s` is the derivative at `0` of `χ` on the positive real scalars.

## Declarations

- `hasDerivAt_extendNormOneAction_pointsExp χ π S s ξ hχ hξ X x`: if `S` is a subspace of
  the Hilbert space `V`, `ξ` differentiates `π` on `S` along every curve
  `t ↦ normOnePointsExp D C (t • X)`, and the central character `χ` has derivative `s` at
  `0` on the positive scalars, then `t ↦ extendNormOneAction σ χ π (D.pointsExp C (t • X))
  x` has derivative `extendNormOneLieAction D C s ξ (1 ⊗ X) x` at `0` for every real Lie
  algebra element `X`. This is `harrisNormOneExponentialDerivative` with the
  unitary projection of `X` and the multiplier of the complexified chart rewritten.
- `signedNormOneExtension D C π hπ hirr hadm ξ hGK hdiff χ s hχ hs`: the
  `RealRepresentation` on `V` with action `extendNormOneAction σ χ π`. Its inputs are a
  continuous, topologically irreducible action `π` of `G₁` whose restriction to the
  compact group is admissible, a Lie action `ξ` of the unitary Lie algebra on its finite
  vectors making them a Harish-Chandra module for the stabilizer pair, the derivative
  hypothesis `hdiff` along the curves `normOnePointsExp`, a continuous central character
  `χ`, and the derivative `s` of `χ` at `0` on the positive scalars. Continuity,
  irreducibility and admissibility come from
  `isContinuousRepresentation_extendNormOneAction`,
  `isTopologicallyIrreducible_extendNormOneAction_iff` and
  `isAdmissible_extendNormOneAction`. The Harish-Chandra module property comes from
  `harrisNormOneGKExtension` and `isGKModule_of_equiv`.
- `signedNormOneExtension_action`: on `g ∈ G₁` the action is `π g`.
- `isPacketMember_signedNormOneExtension`: let `ρ` be an irreducible coefficient system
  with central character `χ`. Extend `π` by `χ⁻¹`. The result is a packet member
  (`IsPacketMember D C ρ μ χ`) when `π` is unitary, its finite matrix coefficients are
  square-integrable for `μ`, the centre of `G` inside `G₁` acts by `χ⁻¹`, and every
  central element of the enveloping algebra of the unitary Lie algebra acts by the same
  scalar under `ξ` and under the dual of `ρ` restricted along `normOneLieInclusion`
  (`HasCommonInfinitesimalCharacter ((coefficientDualLie D ρ).comp inc) ξ`). Unitarity
  and square-integrability are read on `G₁`, where the action is `π`. The central
  character is `hasCentralCharacter_extendNormOneAction_iff`. The infinitesimal character
  is reduced to the norm-one Lie algebra by
  `hasDualInfinitesimalCharacter_iff_normOne_of_centralCharacter`. On that Lie algebra
  `extendNormOneLieAction D C s ξ` restricts to `ξ`, because the multiplier vanishes on the
  image of `normOneLieInclusion`; this is the private lemma
  `extendNormOneLieAction_inclusion`.
