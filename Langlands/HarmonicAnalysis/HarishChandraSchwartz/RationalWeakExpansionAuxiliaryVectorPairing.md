# The component maps of the regular-point weak expansion in compact pictures

The regular-point weak expansion has two component maps for each Weyl index: the forward map
`regularForwardJacquetMap` on Jacquet modules and the opposite map `oppositeDualMap` on smooth
functionals (module `RationalWeakExpansionMapsOn`). This module reads both in the fixed compact
pictures over `K` and `K'`. With the results here, an identity between pairings of compact
pictures becomes an identity for the functional `oppositeDualMap ℓ` at forward images.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- The proof of V.1.1 gives the normalized restrictions of the two intertwined sections to `M'`
  on printed p. 289 (one-based PDF p. 55). The coefficient identity on p. 290 pairs these
  restrictions. The proof of (4) uses the induced pairing on a dual section supported in
  `P'(Ū' ∩ K)` on p. 292.

The source does not state these lemmas. They express in the Library's compact pictures the
restriction of induced sections to `K` and the pairing of an induced representation with the
induction of the contragredient, which the source uses without comment.

## Generic sections

These sections work for a semidirect decomposition `P = M ⋉ U` of a closed subgroup of a
nonarchimedean locally compact group `G`, an open compact subgroup `K` with `G = P K`
(`hPK`), unramified characters `ν` of `M` and a smooth representation `A` of `M`. For an
unramified character `z`, `B(z)` is the twist of `A` by `z`, `κ(z)` is the compact chart
`unramifiedNormalizedInductionCompactEquiv` from the normalized induction of `B(z)` to the
compact picture `CompactInductionPicture h K A`, and `κᵛ(z)` is the dual compact chart
`normalizedDualCompactEquiv` for the contragredient.

### Chart

- `unramifiedNormalizedInductionCompactEquiv_symm_eval`: the inverse chart of a compact-picture
  section `f` takes the value `f(k)` at every `k ∈ K`.
- `normalizedDualCompactEquiv_symm_pairing`: the inverse dual chart of a section `a` of the
  contragredient's compact picture takes, at `k ∈ K`, the functional `a(k)`.
- `integral_chart_eq_compactPictureDualPairing`: the compact pairing
  `compactPictureDualPairing h K hK A b a` is the integral over `K` (measure
  `CompactInduction.measure K hK`) of the pairing of the inverse charts of `a` and `b` at `k`.
- `integral_eq_compactPictureDualPairing_of_eq`: the same identity with the twisted sections
  `w`, `w'` given as variables together with `w = κ(z)⁻¹ b` and `w' = κᵛ(z)⁻¹ a`.

### Average

`averageMap_eq_restrict`: let `ρ` be a smooth representation of a topological group `G`, `K`
an open subgroup and `Q` an open compact subgroup of `G`. Let `Q'` be an open compact subgroup
of `K` with the same elements as `Q` (`hQQ'`). Then the average over `Q`
(`Compact.averageMap`) of a vector equals its average over `Q'` for the restriction of `ρ` to
`K`. Both averages are means over the same finite orbit.

### ChartAverage

`unramifiedNormalizedInductionCompactEquiv_averageMap`: for an open compact subgroup `Q ≤ K` of
`G`, the chart turns the average over `Q` into the compact-picture average:
`κ(z)(e_Q f) = compactFixedAverage h K hK Q A (κ(z) f)`. Here `compactFixedAverage` is the
average over `Q ∩ K` by right translation (module `CompactPictureNondegeneracy`). The proof
rewrites `e_Q` as the average over `Q` seen in `K` (`averageMap_eq_restrict`). The chart
intertwines the actions of `K`, so it commutes with the averages (`Compact.averageMap_commute`).

### IntegralDual

This section assumes in addition that `G` is unimodular (`hG`) and that the modular
character of `P` is the modulus of its action on `U` (`hδ`). These are the hypotheses of the
integral dual `CompactInduction.integralDualEquiv`, the isomorphism from the smooth dual of the
normalized induction of an admissible `B(z)` to the normalized induction of its contragredient.

`compactPictureDualPairing_integralDualEquiv`: for a smooth functional `ℓ` on the normalized
induction of `B(z)` and a compact-picture section `s`,

`⟨s, κᵛ(z)(integralDualEquiv ℓ)⟩_K = ℓ(κ(z)⁻¹ s)`.

The proof writes the left side as an integral over `K`
(`integral_eq_compactPictureDualPairing_of_eq`) and applies the defining pairing identity
`CompactInduction.integralDualEquiv_pairing`.

## Concrete section

The setting is that of `oppositeDualMap` (module `RationalWeakExpansionMapsOn`): a connected
reductive group `G` over a nonarchimedean local field `F` with a maximal split torus `i` and a
generic cocharacter `ν`, standard Levi subgroups `M = M_I` and `M' = M_{I'}`, a standard
cocharacter `ζ` for `I` and an element `n` of the normalizer with `ⁿM ⊆ M'`, a standard
cocharacter `ζ'` for `I'`, a compact open subgroup `K` of `G(F)` with the Iwasawa decomposition
for the minimal parabolic, an irreducible admissible representation `π` of `M(F)`, and the
lower ambient group `L` with its compact open subgroup `K'` and `L(F) = P(χ_s) K'` (`hPK'`).
For a unitary unramified character `z` of `M(F)`, `induced z` is the normalized induction of
the twist representative of `π` by `z`, `κS` and `κSᵛ` are the compact charts over `K` for `π`,
`δ` identifies the lower compact pictures of the pullback of `π^∨` and of the contragredient of
the pullback of `π`, and `Eᵢ(z)` is the integral dual `CompactInduction.integralDualEquiv` for
`induced z`.

- `oppositeDualMap_apply_forward`: let `p₊` and `p₋` be continued pairs of the positive factor
  (cocharacter `ζ'`, representation `π`) and of the negative factor (cocharacter `-ζ'`,
  representation `π^∨`) whose regular regions contain the auxiliary parameters of
  `x = Φ⁻¹ z` and of `x⁻¹`. Let `P` and `Q` be the continued compact factors
  `cFactorContinuedOnCompact` at `x` and at `x⁻¹`. Then for every vector `v` of `induced z` and
  every smooth functional `ℓ` on it,

  `(oppositeDualMap ℓ)(regularForwardJacquetMap (Jacquet.mk v)) = ⟨P (κS(z) v), δ (Q (κSᵛ(z) (Eᵢ(z) ℓ)))⟩_{K'}`.

  The proof evaluates `oppositeDualMap` through `oppositeContinuedFactor_mk_eq` and
  `oppositeContinuedFactor_mk`, with the Levi subgroup normalizing the opposite unipotent
  radical (`standardLeviPoints_le_normalizer_standardOppositeUnipotentPoints`). It identifies the
  two twisted sections with the inverse charts of `P (κS(z) v)` and `δ (Q (κSᵛ(z) (Eᵢ(z) ℓ)))`
  (`regularForwardJacquetMap_mk`, `cFactorContinued_vector_pos`, `cFactorContinued_vector_neg`).
  It then applies `integral_eq_compactPictureDualPairing_of_eq` over `K'`.
- `compactPictureDualPairing_integralDual`: for every compact-picture section `s` of `π` over
  `K`, `⟨s, κSᵛ(z)(Eᵢ(z) ℓ)⟩_K = ℓ(κS(z)⁻¹ s)`. This is
  `compactPictureDualPairing_integralDualEquiv` for the standard parabolic `P_I`. Unimodularity of
  `G(F)` is `rationalReductiveUnimodularity`, the modular character identity is
  `modularCharacter_standardParabolicPoints`, and admissibility of the twist is part of the
  twist representative.
