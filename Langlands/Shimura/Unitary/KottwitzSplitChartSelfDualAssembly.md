# The singular orbital identity at the split charts from its factors

This module proves `SplitChartSingularOrbitalIdentityStatement` (module
`KottwitzSplitChartSingularParts`) assuming three component statements. These are the factor
singular identity, the product formulas for self-dual measures, and the comparison of split ranks
of centralizer models with lengths of centralizer algebras at the split charts.

## Main results

- `splitChartSingularOrbitalIdentity_of_factor`: assume
  - `UpperFactorSingularIdentityStatement` (module `KottwitzSplitChartFactorSingularStatement`),
  - `SelfDualPiStatement` in the universes `{0, v, v, 0}` and `{0, v, max v uU, uU}`,
  - `SplitChartCentralizerLengthStatement` (module `KottwitzSplitCentralizerLengthStatement`),
    whose premise, the split rank formula `SemisimpleUnitsSplitRankStatement` in the universes
    `{0, v}` and `{0, max v uU}`, is `GroupScheme.semisimpleUnitsSplitRank`.

  Then `SplitChartSingularOrbitalIdentityStatement` holds. Its axioms are `propext`,
  `Classical.choice` and `Quot.sound`.
- `exactNormSelfDualIdentityAt_of_factor`: assume the factor singular identity and the product
  formulas. At a semisimple `γ` of a split chart of rank `r + 1`, `ExactNormSelfDualIdentityAt`
  (module `KottwitzSplitSelfDualConjugation`) holds.

## Proof of `exactNormSelfDualIdentityAt_of_factor`

Let `x` be stably conjugate to `γ` and `δ ∈ G(L)` with `D.norm δ = D.extendPoints x`. Let `mx`,
`md` be centralizer measures with `NondegenerateSelfDualCentralizerMeasures h ψ mx md`: the
trace forms `B_x`, `B'_δ` are nondegenerate and `SelfDualCentralizerMeasures h ψ mx md` holds
with scalar `l`. Let `nx`, `nd` be compatible quotient measures. Write `y = baseCoordinates c h x` and
`z = canonicalExtensionCoordinates D h δ`.

1. Exact norms in coordinates. For every upper place `w`, `cyclicNorm (z_w) = baseChange (y_w)`.
   At the multiplier, the cyclic norm of `z₁` is the scalar extension of `y₁`
   (`canonicalExtensionCoordinates_norm_fst`, `extensionCoordinates_extendPoints_fst` and their
   multiplier versions). The fundamental lemma for `GL_1` (`multiplier_twistedMatchingVia`)
   gives an isomorphism `Ψ` of the multiplier centralizers by scalar extension, and matching
   through `Ψ`.
2. Factor measures. Take `my_w`, `m₁`, `mz_w` to be the pullbacks of the unit Haar measures of
   the self-dual measures of the factor trace forms, and `mz₁ = Ψ_* m₁`. By
   `eq_smul_map_ordinaryCentralizerCoordinates_symm`,
   `eq_smul_map_twistedCentralizerCoordinates_symm` and
   `map_multiplierTwistedCentralizerUnitsEquiv_symm` (module
   `KottwitzSplitSelfDualFactorMeasures`), `mx = l • M₀` and `md = l • M'₀`. Here `M₀` and `M'₀`
   are the transported products of the factor measures.
3. The scalar. `M₀` is a Haar measure, so `0 < l < ∞`
   (`smul_ne_zero_ne_top_of_isHaarMeasure`).
4. Right invariance. `M₀ = l⁻¹ • mx` and `M'₀ = l⁻¹ • md` are right invariant, so the product
   measures are, and then every factor measure is
   (`isMulRightInvariant_factors_of_prod`, from `isMulRightInvariant_fst_of_prod`,
   `isMulRightInvariant_snd_of_prod` and `isMulRightInvariant_of_pi`).
5. Products of orbital integrals. With compatible quotient measures on the factors
   (`compatibleMeasureExists`), `exists_ordinaryProduct` and `exists_twistedProduct` give quotient
   measures `ν₀`, `ν'₀` compatible with `(mF, M₀)` and `(mU, M'₀)`. For these, the orbital
   integral of `f_j` at `x` is `Π_w O_{y_w}(b_w(Π_s f_{w,s})) · O_{y₁}(b₁(f_mult))`. The twisted
   orbital integral of `φ_j` at `δ` is `Π_w TO_{z_w}(φ_w) · TO_{z₁}(f_mult)`.
6. Scaling of quotient measures. Since `M₀ = l⁻¹ • mx`, `IsCompatible.smul_eq_smul` gives
   `nx = l⁻¹ • ν₀`, and likewise `nd = l⁻¹ • ν'₀`.
7. Factor identities. At each upper place the factor measures satisfy `FactorSelfDualMeasures`
   (`factorSelfDualMeasures_upper`). The factor singular identity gives
   `O_{y_w} = (-1)^{len C_{y_w} - len C'_{z_w}} TO_{z_w}`, and matching gives
   `O_{y₁} = TO_{z₁}`.
8. The sign. `len C_x = Σ_w len C_{y_w} + 1` and `len C'_δ = Σ_w len C'_{z_w} + 1`
   (`length_chartCentralizerAlgebra`, `length_twistedChartCentralizerAlgebra`). All lengths are
   finite (`length_self_ne_top`), so the product of the factor signs is
   `(-1)^{len C_x - len C'_δ}` (`prod_neg_one_zpow_toNat`).

## Supporting results

- `twistedOrbitFunction_piTwist`, `twistedOrbitalIntegral_piTwist`: for a product twist
  `piTwist θ`, the twisted orbital integral of a product function is the product of the factor
  twisted orbital integrals. The coset space of the product twisted centralizer must carry the
  product of the factor quotient measures (`piLeftQuotientHomeomorph`). This is the twisted
  version of `orbitalIntegral_piTensor`.
- `exists_ordinaryProduct`: the product formula at `x`, from `exists_compatible_piLeftQuotient`,
  `orbitalIntegral_piTensor`, `twistedOrbitalProduct` for `(baseCoordinates c h).symm`,
  `eq_map_baseCoordinates_symm` and `complexHeckeFunction_fj_eq_splitProductBaseChange`. The
  centralizer measure produced by `twistedOrbitalProduct` is the transported product of the
  factor measures.
- `exists_twistedProduct`: the product formula at `δ`, from `exists_compatible_piLeftQuotient`,
  `twistedOrbitalIntegral_piTwist`, `twistedOrbitalProduct` for
  `(canonicalExtensionCoordinates D h).symm`, `map_canonicalExtensionCoordinates` and
  `canonicalExtensionFunction_coordinates`.
- `prod_neg_one_zpow_toNat`, `smul_ne_zero_ne_top_of_isHaarMeasure`,
  `isMulRightInvariant_factors_of_prod`, `nnreal_smul_measure_eq`: the helper results used in
  steps 3, 4 and 8.

## Proof of `splitChartSingularOrbitalIdentity_of_factor`

Fix the data of the statement and a semisimple `γ`. The rank is positive (`TestDatum.rank_pos`),
say `r + 1`. `singularOrbitalIdentityAt_of_nondegenerateSelfDual` reduces
`SingularOrbitalIdentityAt B γ` to `NondegenerateSelfDualSingularOrbitalIdentityAt h B γ`, and
`nondegenerateSelfDualSingularOrbitalIdentityAt_of_exactNorm` reduces this to
`ExactNormSelfDualIdentityAt h B γ` (all in module `KottwitzSplitSelfDualConjugation`), which
`exactNormSelfDualIdentityAt_of_factor` proves.

## Origin

This is the reduction of the comparison of orbital integrals at singular semisimple elements to
the factors of a split group. The centralizer measures are normalized compatibly through the
inner twist, and the sign is the Kottwitz sign. The reference is Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §3.
