# The opposite map at a compact-average test functional

This module turns a compact-picture section `t` of the lower induction of the smooth dual of `π`
into a smooth functional `w` on the lower induced representation. It then shows that, under the
dual identity for the continued compact factors, the opposite map `oppositeDualMap` carries the
functional `f ↦ w(α(mk(e_Q f)))` to `γ w` on the forward images of the Jacquet classes. Here `e_Q`
is `Compact.averageMap` on the ambient induction for a compact open subgroup `Q ≤ K`, `mk`
takes the Jacquet class of an induced vector, `α` is the forward Jacquet map, and `γ` is the
source gamma. The theorem assumes the dual identity proved by `pairing_continuedFactor_of_goodDomain`
(module `RationalWeakExpansionAuxiliaryCompactIdentity`) with `c₀ = 1`.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- The proof of V.1.1 (4), printed p. 292 (one-based PDF p. 58), evaluates
  `J_{P̄'|P'}(π̌')v̌` at `1` for an ambient dual section `v̌` supported in `P'(Ū' ∩ K)`.

The source does not state these lemmas. They are derived steps of the comparison used for (4):
the functional `w` plays the part of the test functional on the Jacquet module, and the
identity of `oppositeDualMap_lowerTest_of_pairing` is the step that compares the c-function of
the contragredient with `γ` on that functional. The source proves (4) through asymptotics. Here
the comparison is made at parameters where the intertwining integrals converge, and it is then
continued in the parameter (module `RationalWeakExpansionAuxiliaryContinuation`).

## A general lemma on the integral duality

`smoothDualPairing_integralDualEquiv_symm` (namespace `Langlands.Plancherel`): in the setting of
`CompactInduction.integralDualEquiv`, let `B` be the twist of `A` by an unramified character `z`,
assumed admissible. For a compact-picture section `a` of the smooth dual of `A`, the smooth
functional `Eᵢ⁻¹(κᵛ⁻¹ a)` on the normalized induction of `B` takes at `y` the value

`⟨κ y, a⟩_K`,

where `Eᵢ` is the integral duality, `κ` the compact chart (`unramifiedNormalizedInductionCompactEquiv`),
`κᵛ` the dual compact chart (`normalizedDualCompactEquiv`), and `⟨·,·⟩_K` the compact-picture
pairing `compactPictureDualPairing`.

Proof: `compactPictureDualPairing_integralDualEquiv` (module
`RationalWeakExpansionAuxiliaryVectorPairing`) applied to `Eᵢ⁻¹(κᵛ⁻¹ a)` and `κ y`, after cancelling
`Eᵢ ∘ Eᵢ⁻¹`, `κᵛ ∘ κᵛ⁻¹` and `κ⁻¹ ∘ κ`.

## The lower test functional

Notation: `τ(z)` is the lower induced representation of `M'(F)` at the unitary unramified
character `z` (the normalized induction along the lower parabolic of the conjugated twist,
composed with `leviRationalPointHomeomorph`). `K'` is a compact open subgroup of the lower ambient
group with the Iwasawa factorization. `δ` identifies the compact picture of the pullback of the
contragredient with that of the contragredient of the pullback (`compactInductionPictureEquiv`
along `contragredientPullbackIso`).

`lowerTestFunctional z t` is the smooth functional on `τ(z)` obtained from `δ t` by the inverse
dual compact chart, the inverse of the lower integral duality `lowerDualEquiv`, and the pullback
`smoothDualPullbackLinearEquiv` along `leviRationalPointHomeomorph`.

- `lowerTestFunctional_ne_zero`: if `t ≠ 0` then `lowerTestFunctional z t ≠ 0`, since the
  functional is the image of `t` under a composite of linear equivalences.
- `lowerTestFunctional_apply`: its value at `y` is `⟨κ y, δ t⟩_{K'}`. This is
  `smoothDualPairing_integralDualEquiv_symm` for the lower data, with the unimodularity of the
  lower ambient group (`rationalReductiveUnimodularity`) and the modular character of its
  parabolic (`DynamicInducedOrbit.parabolic_modularCharacter_eq`).
- `lowerTestFunctional_forward`: at the forward image `α(mk v)` of the Jacquet class of a vector
  `v` of the induced representation, its value is `⟨C₊(κ_S v), δ t⟩_{K'}`, where `C₊` is the
  continued positive compact factor (`cFactorContinuedOnCompact`) and `κ_S` the compact chart of
  the induced representation. Proof: `regularForwardJacquetMap_mk` and
  `cFactorContinued_vector_pos` express `α(mk v)` as the inverse chart of `C₊(κ_S v)`, and then
  `lowerTestFunctional_apply` applies.

## The opposite map at the test functional

`oppositeDualMap_lowerTest_of_pairing`: let `t` be as above, `w = lowerTestFunctional z t`, and
`Q ≤ K` an open compact subgroup. Let `C₊` and `C₋` be the continued compact factors at `x` and
`x⁻¹`, for continued pairs regular there. Assume

`γ⁻¹ ⟨C₊ s, δ (C₋ b̌)⟩_{K'} = ⟨C₊ s, δ t⟩_{K'}` for every `s`,

for every section `b̌` of the contragredient's compact picture with
`⟨s', b̌⟩_K = ⟨C₊ (E_Q s'), δ t⟩_{K'}` for all `s'`, where `E_Q` is `compactFixedAverage`. Let
`ℓ_Q` be a smooth functional on the induced representation with `ℓ_Q(f) = w(α(mk(e_Q f)))` for
the ambient average `e_Q = Compact.averageMap`. Then for every induced vector `v`,

`(oppositeDualMap ℓ_Q)(α(mk v)) = γ · w(α(mk v))`.

Proof: by `oppositeDualMap_apply_forward` (module `RationalWeakExpansionAuxiliaryVectorPairing`),
the left side is `⟨C₊(κ_S v), δ(C₋ b̌)⟩_{K'}`, where `b̌ = κ_Sᵛ(Eᵢ ℓ_Q)`. The pairings of `b̌` are
`⟨s, b̌⟩_K = ℓ_Q(κ_S⁻¹ s) = ⟨C₊(E_Q s), δ t⟩_{K'}`. This uses
`compactPictureDualPairing_integralDual`, the hypothesis on `ℓ_Q`, `lowerTestFunctional_forward`,
and the compatibility of the compact chart with the averages
(`unramifiedNormalizedInductionCompactEquiv_averageMap`). The assumed identity at `s = κ_S v`,
together with `lowerTestFunctional_forward` and `γ ≠ 0` (`gammaReal_complex_ne_zero`), gives the
claim.
