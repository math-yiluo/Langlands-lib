# The common-Levi weak-term integral from its analytic inputs

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralReduction`.

The main theorem `commonLeviWeakIntegralStatement_of_inputs` proves
`CommonLeviWeakIntegralStatement` (module `RationalSemistandardWavePacketWeakIntegral`)
from the four propositions of `RationalSemistandardWavePacketWeakIntegralInputs`:

- `OppositeConstantTermThresholdStatement` (the threshold of step (2));
- `OppositePositiveConstantTermDecayStatement` (the bound (4));
- `OppositeWeakConstantTermIntegrabilityStatement` (integrability over the orbit of the
  weak constant terms);
- `CommonLeviWeakIntegrabilityStatement` (integrability of the weak integrand on `U'`).

The module does not prove these four propositions. Everything else in steps (1)–(5) of
Waldspurger's proof of VI.4.1(ii) (printed pp. 307–310) is proved here or taken from the
Library. Notation is as in `RationalSemistandardWavePacketWeakIntegralInputs`: `χ`
presents `q`, `a = χ(τ)`, `c = χ⁻¹(τ) = a⁻¹`, `U'` and `Ū'` are the radicals of `P(χ)`
and `P(χ⁻¹)`, `δ = δ_{U'}` is `semistandardUnipotentModulus q`, and
`D = δ_{Ū'}^{1/2}` is `Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter χ)`.

## Generic lemmas

Namespace `Langlands.HarishChandraSchwartz`.

- `weakPart_add_of_mem`, `weakPart_smul_of_mem`: on the sum of the weak and positive
  exponent spaces, `weakPart` is additive and commutes with scalars. Both use the
  uniqueness `weakPart_eq_of_mem`.
- `weakPart_translate`: for `φ` in that sum, a scalar `s`, `m₀` and an element `z`
  commuting with the translation group, the weak part of `y ↦ s φ(m₀ y z)` is
  `y ↦ s φ^w(m₀ y z)`. The map `ψ ↦ (y ↦ s ψ(m₀ y z))` is linear and commutes with the
  right translations, so it maps every joint generalized eigenspace into itself
  (`mapsTo_jointGenEigenspace_of_commute`) and preserves both exponent spaces; the
  uniqueness `weakPart_eq_of_mem` then identifies the weak part.
- `compressedAction_pow_apply_of_commute`: if a linear map `E` commutes with a smooth
  representation and fixes a fixed vector `w`, then it fixes every compressed image
  `Tⁿw`. The proof uses the naturality `Jacquet.compressedAction_natural` of the
  compression in the intertwiner `E`.
- `tendsto_weakError_of_bound`: let `P_n = ∫_O μ f_n`. Suppose that for `n ≥ N` and every
  `ω`, `μ f_n − D_n μ g_n = μ D_n p_n`, with `|D_n| = δ^{n/2}`,
  `|p_n| ≤ A δ^{n/2} rⁿ`, `0 ≤ r < 1` and `|μ| ≤ B`, on a finite measure. Then
  `s δ^{-n} vol (P_n − D_n ∫_O μ g_n) → 0` for all scalars `s` and `vol`. The difference
  is the integral of `μ D_n p_n`, whose norm is at most `B A δⁿ rⁿ` times the total mass,
  and the claim follows by `squeeze_zero_norm'`.

## Constant terms along the opposite parabolic

Namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

- `hasDynamicConstantTerm_translate`, `dynamicConstantTerm_mem_sup`: two-sided translates
  by points of the dynamic Levi of a function with a constant term again have one, and a
  constant term lies in the sum of the weak and positive exponent spaces
  (`mem_sup_of_isRightFinite`).
- `weakPart_dynamicConstantTerm_translate`: the weak part of the constant term of
  `x ↦ f(m₀ x z)` is `y ↦ D(m₀) D(z) f^w(m₀ y z)`. This combines
  `Jacquet.dynamicConstantTerm_mul_left`, `Jacquet.dynamicConstantTerm_mul_right` and
  `weakPart_translate`; the point `χ(τ)` commutes with the dynamic Levi.
- `dynamicHalfModulus_one`, `dynamicHalfModulus_pow`: the half modulus is multiplicative.
- `sqrt_unipotentModulus_mul_oppositeHalfModulus`: for `x ∈ M'`,
  `δ_{U'}(x)^{1/2} δ_{Ū'}(x)^{1/2} = 1`. This is the reciprocity of the moduli of
  opposite radicals, `RationalPointFamily.dynamicOppositeHaarReciprocity_of_reflection_centralSplitTorus`,
  applied with the Library's `relativeRootReflectionExistence` and
  `centralSplitTorusCharacter`.
- `dynamicCocharPoint_inverseCocharacter_eq`, `coe_dynamicCocharPoint_inverse_pow`:
  `χ⁻¹(τ) = χ(τ)⁻¹`, also for powers.
- `oppositeHalfModulus_dynamicCocharPoint`, `oppositeHalfModulus_pow_mul_pow`:
  `D(c) = δ(a)^{1/2}` and `D(cⁿ) D(aⁿ) = 1`.
- `oppositeWeakConstantTerm_inv_pow`, `oppositeWeakConstantTerm_add`,
  `oppositeWeakConstantTerm_smul`: the weak constant term at `a⁻ⁿ` is the weak part at
  `cⁿ`, and the weak constant term is linear on functions with a constant term.
- `sub_weak_eq_positive_of_constantTerm`: if `D(cⁿ)⁻¹ φ(cⁿ) = φ_{P̄'}(cⁿ)`, then
  `z φ(a⁻ⁿ) − D(cⁿ) z φ^w_{P̄'}(a⁻ⁿ) = z D(cⁿ) φ^+_{P̄'}(cⁿ)` for every scalar `z`.

## Orbit coefficients

- `hasDynamicConstantTerm_componentCoefficient` (Waldspurger I.6.2): every orbit
  coefficient `E^G_P Y_ω` has a constant term along the powers of `χ(τ)`, for any
  cocharacter `χ` and `τⁿ → 0`. The coefficient is a coefficient of the admissible
  normalized induction of a representative of `ω`
  (`SourcePacket.coefficientMap_representative`,
  `CompactInduction.range_coefficientMap`), so `Jacquet.dynamicConstantTerm_spec`
  applies.
- `componentCoefficient_act`: `E^G_P (g·Y)_ω(x) = E^G_P Y_ω(g₂⁻¹ x g₁)`.
- `oppositeWeakConstantTerm_translate` (the change of variables of p. 309): if
  `g₁ = aⁿ u'`, then the weak constant term at `a⁻ⁿ` of the coefficient of
  `(g₁, 1)(1, m⁻¹) v` is `D(m) D(aⁿ)` times the weak constant term at `m` of
  `x ↦ E^G_P v_ω(x u')`.
- `componentOrbitIntegrable`, `exists_norm_componentDensity_le`: the orbit integrands of
  the packet are integrable and the density is bounded, since the orbit is compact and
  the density and coefficients are continuous.
- `exists_weakOrbitForm`: if the orbit integrands of the weak constant terms at `x` are
  integrable for every section, then `Y ↦ ∫_O μ(ω)(E^G_P Y_ω)^w_{P̄'}(x) dω` is a linear
  form.
- `trace_mul_weakOrbitIntegral_eq` (steps (3)–(5)): let `H` be a compact open subgroup
  contracted by `a`, `w = (1, m⁻¹) v` fixed by `H` in the first factor, and `T` the
  compressed action of `a`. Then
  `mes(H ∩ U') ∫_O μ(ω)(E^G_P (Tⁿw)_ω)^w_{P̄'}(a⁻ⁿ) dω = D(m) D(aⁿ) ∫_{H∩U'} e'(a⁻ⁿ u aⁿ) du`.
  The linear form `Λ` of `exists_weakOrbitForm` at `a⁻ⁿ` and the Library's
  `integral_radicalTrace_mul_pow_eq` give `mes(H ∩ U') Λ(Tⁿw) = ∫_{H∩U'} Λ((u aⁿ, 1) w) du`.
  Then `u aⁿ = aⁿ (a⁻ⁿ u aⁿ)` and `oppositeWeakConstantTerm_translate` evaluate each
  `Λ((u aⁿ, 1) w)`.

## Proof of the main theorem

Fix the hypotheses, `τ`, `t`, `q` with `q.levi = t.1.levi`, `v` and `m`. The
integrability clause is `CommonLeviWeakIntegrabilityStatement`. For the identity:

1. The smooth action fixes `w = (1, m⁻¹) v` on an open subgroup `L` of `G × G`. The
   opposite Iwahori contraction basis at `a` (`Jacquet.hasOppositeIwahoriContractionBasis_cocharPoint`,
   transported to `levi q` and `radical q` by `CocharacterPresentation.levi_eq` and
   `radical_eq`) gives a compact open `H` with `H × 1` and `1 × H` inside `L` and with
   `IsIwahoriContraction H U' M' Ū' a`.
2. Steps (1)–(2): `rationalSemistandardWavePacketRadicalLimit`, with the radical
   integrability from `integrable_semistandard_radical` (module
   `RationalSemistandardRadicalConvergence`), gives
   `X_n = δ(m)^{1/2} δ(a)^{-n} mes(H ∩ U') f_{Tⁿw}(a⁻ⁿ) → f^{(P')}(m)`, where the
   limit is `constantTermInd` at `(1, m)`.
3. The expanded traces exhaust `U'` (`tendsto_radicalIntegral_of_iwahoriContraction`
   with the integrability clause): `W_n = δ(a)^{-n} ∫_{H∩U'} e'(a⁻ⁿ u aⁿ) du → ∫_{U'} e'`.
4. Each `Tⁿw` is fixed by `H` in both factors: in the first since it is a fixed vector,
   in the second by `compressedAction_pow_apply_of_commute` with `E = (1, h)`, which
   commutes with the first factor.
5. For `n ≥ max N₁ N₂`, with `N₁` from `OppositeConstantTermThresholdStatement` at `H`
   and `N₂` from `OppositePositiveConstantTermDecayStatement` at `H` and `w`,
   `sub_weak_eq_positive_of_constantTerm` splits each orbit integrand into the weak term
   and `D(cⁿ)` times the positive term. `tendsto_weakError_of_bound`, with
   `|D(cⁿ)| = δ(a)^{n/2}` and the bounded density, shows that
   `E_n = δ(m)^{1/2} δ(a)^{-n} mes(H ∩ U') (f_{Tⁿw}(a⁻ⁿ) − D(cⁿ) ∫_O μ(ω)(E^G_P(Tⁿw)_ω)^w_{P̄'}(a⁻ⁿ) dω) → 0`.
   The integrability of the weak orbit integrands is `OppositeWeakConstantTermIntegrabilityStatement`.
6. `trace_mul_weakOrbitIntegral_eq`, `δ(m)^{1/2} D(m) = 1` and `D(cⁿ) D(aⁿ) = 1` give
   `X_n = W_n + E_n` for every `n`, so `f^{(P')}(m) = ∫_{U'} e'` by uniqueness of limits.

The main theorem is elaborated with a raised heartbeat limit
(`set_option maxHeartbeats 4000000 in`).

## Relation to the source

This follows Waldspurger's proof of VI.4.1(ii), printed pp. 307–310, with two
differences in form. The source writes `f^{(P')}(m) = X^w + X^+` and shows `X^+ = 0`;
here the weak limit and the vanishing error are combined directly, so the existence of
each limit separately is not needed. The source evaluates `X^w` through Waldspurger's
Iwasawa form `δ_{P̄'}(m_{P̄'}(u'))^{1/2} e(u')`; here the weak integrand is the right
translate `e'(u')` of `commonLeviWeakIntegrand`, as in the statement.

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
proof of Proposition VI.4.1, printed pp. 307–310.
