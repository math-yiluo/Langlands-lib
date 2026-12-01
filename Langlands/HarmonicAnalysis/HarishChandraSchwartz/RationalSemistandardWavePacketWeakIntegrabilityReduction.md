# Convergence of the common-Levi weak-term integral from its two inputs

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityReduction`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

The main theorem `commonLeviWeakIntegrabilityStatement_of_inputs` proves
`CommonLeviWeakIntegrabilityStatement` (module
`RationalSemistandardWavePacketWeakIntegralInputs`). That statement is the convergence of `X^w`
in Waldspurger's proof of VI.4.1(ii), printed p. 310. The proof uses the two propositions of
`RationalSemistandardWavePacketWeakIntegrabilityInputs`:

- `CommonLeviWeakPacketDecayStatement`, the bound VI.3 (5) on the common Levi;
- `OppositeIwasawaLeviWeightIntegrabilityStatement`, the integrable majorant of the opposite
  Iwasawa weight on the radical (Lemma II.4.3).

This module does not prove these two propositions. Everything else in the argument is proved
here or taken from the Library. Notation is as in
`RationalSemistandardWavePacketWeakIntegrabilityInputs`. `χ` presents `q`, `M' = levi q`,
`U' = radical q`, `P̄' = P(χ⁻¹)`, `Ū'` is the radical of `P̄'`, and
`D = Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter χ)` is the half modulus
`δ_{P̄'}^{1/2}`.

## Local instances

The Levi models `LeviModel p` are given the instances `IsAffineHom` and
`LocallyOfFiniteType` of their structure morphisms, from the reductivity and smoothness of
the model. The spherical function `s.model.literalXi` needs them.

## The opposite Iwasawa decomposition

- `oppositeDynamicLevi_le_levi` from `RationalSemistandardWavePacketWeakDomination`: the Levi `Z(χ⁻¹)(F)` of `P̄'` lies in `M'`. It is the
  centralizer of `χ⁻¹`, which equals that of `χ` (`Dynamic.centralizer_inverseCocharacter`),
  and that is `M'` (`CocharacterPresentation.levi_eq`). With the Library's
  `levi_le_oppositeDynamicLevi`, the two Levis are equal.
- `exists_levi_mul_oppositeRadical_mul`: if `G(F) = P̄' K` (`OppositeIwasawaFactorization`),
  every `g` is a product `z n k` with `z ∈ M'`, `n ∈ Ū'` and `k ∈ K`. The proof takes the
  parabolic factor of `g` from `sourceIwasawaCoordinates` for the dynamic semidirect
  decomposition of `P̄'`. Its Levi coordinate gives `z` and its radical coordinate gives `n`.
  `sourceIwasawaCoordinates_spec` then gives `k ∈ K`.

## Constant terms of translated orbit coefficients

- `dynamicConstantTerm_componentCoefficient_mul_radical` from `RationalSemistandardWavePacketWeakRegularizationReduction` (Waldspurger I.6.2,
  `(ρ(n) f)_P = f_P`): for any cocharacter `χ`, `τⁿ → 0` and `n` in the radical `U(χ)(F)`,
  the constant term along the powers of `χ(τ)` of `x ↦ E^G_P Y_ω(x n)` equals that of
  `E^G_P Y_ω`. The orbit coefficient is a coefficient of the admissible normalized induction
  of a representative of `ω` (`SourcePacket.coefficientMap_representative`,
  `CompactInduction.range_coefficientMap`,
  `normalizedInductionFunctor_obj_isAdmissible`), so the Library's
  `Jacquet.dynamicConstantTerm_mul_radical` applies.
- `hasDynamicConstantTerm_componentCoefficient_mul`: right translates of orbit coefficients
  have constant terms. The translate by `n` is the coefficient of `(n, 1) Y`
  (`componentCoefficient_act`), so `hasDynamicConstantTerm_componentCoefficient` applies.
- `weakPart_dynamicConstantTerm_componentCoefficient_mul`: for `w` in the Levi `Z(χ)(F)` and
  `n` in `U(χ)(F)`, the weak part of the constant term of `x ↦ E^G_P Y_ω(x w n)` is
  `y ↦ D(w) (E^G_P Y_ω)^w(y w)`. This combines the Library's
  `weakPart_dynamicConstantTerm_translate` (with left factor `1` and right factor `w`)
  with the radical invariance above and `dynamicHalfModulus_one`.
- `oppositeWeakConstantTerm_mul_levi_radical`: the same identity for `P̄'`, with `z ∈ M'`
  and `n ∈ Ū'`. The weak constant term at `m` of `g ↦ E^G_P Y_ω(g z n)` is
  `D(z) (E^G_P Y_ω)^w_{P̄'}(m z)`.
- `commonLeviWeakIntegrand_eq_of_mul`: if `u = z n k` with `z ∈ M'` and `n ∈ Ū'`, then
  `e'(u) = D(z) ∫_O μ(ω) (E^G_P ((k, 1) v)_ω)^w_{P̄'}(m z) dω`. By
  `componentCoefficient_act`, `E^G_P v_ω(g u) = E^G_P ((k, 1) v)_ω(g z n)`. The previous
  lemma applies under the integral, and the constant `D(z)` comes out of the integral
  (`integral_const_mul`).

## Proof of the main theorem

Fix the hypotheses, `τ`, `t`, `q` with `q.levi = t.1.levi`, a section `v` and `m ∈ M'`.

1. The compact data of the index of `-χ`, whose compact is `K` by
   `SourceCompactCompatibility`, give `G(F) = P̄' K`
   (`oppositeIwasawaFactorization_of_compactData`). The Library's
   `semistandardLeviCompactTrace` gives a model `s` of `M'` carrying the trace of `K`.
2. `OppositeIwasawaLeviWeightIntegrabilityStatement` for `q`, `χ` and `s` gives an exponent
   `e` and, for `m`, an integrable majorant `w`. `CommonLeviWeakPacketDecayStatement` with
   `r = e` gives a constant `c(Y)` for every section `Y`.
3. The map `k ↦ (k, 1) v` on `K` is locally constant, because `v` is fixed by an open
   subgroup in the first factor (`componentFirstAction_isSmooth`). As `K` is compact, its
   range is finite (`IsLocallyConstant.range_finite`). So
   `Cst = Σ_Y |c(Y)|` over this range is a nonnegative bound for all `c((k, 1) v)` with
   `k ∈ K`.
4. The integrand `e'` is continuous. Let `H` be an open subgroup fixing `v` in the first
   factor. If `u⁻¹ y ∈ H`, then `E^G_P v_ω(g y) = E^G_P v_ω(g u)` for all `g` and `ω`
   (`componentCoefficient_act`), so `e'(y) = e'(u)`. Hence `e'` is locally constant.
5. For each `u`, write `u = z n k` (`exists_levi_mul_oppositeRadical_mul`). By
   `commonLeviWeakIntegrand_eq_of_mul` and the decay bound for `(k, 1) v`,
   `|e'(u)| ≤ |D(z)| Cst Ξ^{M'}(m z) (1 + σ(m z))^{-e} ≤ Cst w(u)`. Here `Ξ^{M'} ≥ 0`
   (`rationalXi_nonneg`) and `1 + σ > 0` (`rationalHeight_nonneg`).
6. `Integrable.mono'` with the integrable function `Cst w` concludes.

## Relation to the source

This follows Waldspurger's argument on p. 310. He writes
`e'(u') = δ_{P̄'}(m_{P̄'}(u'))^{1/2} e(u')` with
`e(u') = ∫_O μ(ω) [(E^G_P ψ_ω)^w_{P̄'} (k_{P̄'}(u'), 1)](m m_{P̄'}(u')) dω`. He then bounds
`|e(u')|` by VI.3 (5) and integrates by Lemma II.4.3. Here the identity is proved for every
factorization `u = z n k`, not for fixed Iwasawa coordinates. The source's uniformity in
`k_{P̄'}(u')` comes from the finiteness of the `K`-translates of `v`. The source's integration
is the integrable majorant of the second input.

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
proof of Proposition VI.4.1(ii), printed p. 310. The radical invariance of constant terms
is part of Proposition I.6.2 (p. 249) and the remarks after it (p. 250): the map
`f ↦ f^{ind}_P` takes values in a space induced from `P × P̄`.
