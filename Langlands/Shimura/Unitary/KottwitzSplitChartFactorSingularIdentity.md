# The singular orbital identity on one upper factor of a split chart

This module proves `UpperFactorSingularIdentityStatement` (stated in the module
`KottwitzSplitChartFactorSingularStatement`, whose page gives the setting and the definitions of
`factorCommutant`, `factorTwistedCommutant`, the trace forms and `FactorSelfDualMeasures`).

Let `w` be an upper place of a split unramified chart of size `r + 1`, with completion `K_w`,
`L` the unramified extension of `ℚ_p` of the test datum `D`, of degree `l`, and `Φ` its Frobenius
acting on `K_w ⊗[ℚ_p] L`. For `y ∈ GL_{r+1}(K_w)` semisimple and `z ∈ GL_{r+1}(K_w ⊗ L)` with
cyclic norm `z Φ(z) ⋯ Φ^{l-1}(z) = y`, and right invariant Haar measures `my`, `mz` on the
centralizers normalized by the self-dual measures of the trace forms of the commutant `C_y` of
`y` and of the twisted commutant `C'_z = {X | z Φ(X) = X z}`, the theorem asserts

`O_y(f) = (-1)^{len(C_y) - len(C'_z)} · TO_z(φ)`,

for `f = b(Π_s factorTestFunction D hsplit F w s)` and `φ = upperFactorFunction D hsplit F w`,
the spherical Haar measure on `GL_{r+1}(K_w)`, `upperFactorHaar D F w` on `GL_{r+1}(K_w ⊗ L)` and
compatible quotient measures. Here `len` is the length of the algebra as a module over itself.

## Main theorems

- `upperFactorSingularIdentity : UpperFactorSingularIdentityStatement.{u, v, w, uU}`.
- `SplitChartCyclicFactor.singularIdentity_of_selfDual`: the identity for any continuous cyclic
  coordinates `C : SplitChartCyclicFactor D q e` on `K_w ⊗ L`, any ambient Haar measures `μG`
  (inversion invariant, right invariant, regular) and `μH` (right invariant, regular), and any
  pair `(φ, f)` of Schwartz–Bruhat functions concordant for these measures (`AreConcordant`).
- `ne_zero_ne_top_of_isHaarMeasure_eq_smul`: if a Haar measure `ν` on a weakly locally compact
  group equals `l • μ`, then `l ≠ 0` and `l ≠ ∞`.

## Proof

**`singularIdentity_of_selfDual`.**

1. *Centralizers as unit groups.* The centralizer of `y` is identified with the units of
   `C_y` (`factorCentralizerUnitsEquiv`) and then with the units of the commutant `O[y]` in
   `M_{r+1}(K_w)` (`factorCommutantFixedEquiv`). The twisted centralizer of `z` is identified with
   the units of `C'_z` (`factorTwistedCentralizerUnitsEquiv`) and then, through the zeroth
   cyclic coordinate, with the units of the fixed algebra `S[z]` on the field factor
   (`factorTwistedCommutantFieldEquiv`). All four maps are isomorphisms of topological groups.
2. *One scale.* `FactorSelfDualMeasures` gives one `l` with `my ↦ l • μ_y` and `mz ↦ l • μ_z`,
   where `μ_y` and `μ_z` are the unit Haar measures of the self-dual measures of the two trace
   forms. Since `my` is a Haar measure, `l` is finite and nonzero
   (`ne_zero_ne_top_of_isHaarMeasure_eq_smul`). Transported to `O[y]ˣ` and `S[z]ˣ`, `μ_y` and
   `μ_z` become `factorCommutantUnitHaar ψ y` and `factorTwistedCommutantUnitHaar ψ z`
   (module `KottwitzSplitChartFactorGermValue`), which are therefore right invariant Haar
   measures.
3. *Slice matching.* Since `z` is norm associated with `y` and `y` is semisimple, the ordered
   product of the coordinates of `z` has semisimple cyclic norm
   (`hasSemisimpleCyclicNorm_of_isNormAssociated`). `exists_sliceOrbitalMatching` (module
   `KottwitzSplitChartSliceMatching`) gives neighbourhoods `V_A`, `V_B` of zero, test functions
   `b_A` on `O[y]` and `b_B` on `S[z]` that are slice descents of `f` and `φ`
   (`HasOrdinarySliceIntegralDescent`, `HasFieldSliceIntegralDescent`) for the two unit
   measures, and equality of their orbital integrals at matched slice points.
4. *Germ value.* `germ_value_selfDual` (with the product elliptic germ identity
   `productInnerFormEllipticGermIdentity` and the power shift test transfer
   `powerShiftTestTransfer`) gives `b_A(0) = (-1)^{len(C_y) - len(C'_z)} b_B(0)`.
5. *Values at the centre.* The descents at `u = 1` give `O_y(f)` for the scaled quotient measure
   `l • ny` as `b_A(0)` (`HasOrdinarySliceIntegralDescent.orbitalIntegral_eq`) and `TO_z(φ)` for
   `l • nz` as `b_B(0)` (`HasFieldSliceIntegralDescent.twistedOrbitalIntegral_eq`); the
   centralizer measures `l⁻¹ • my`, `l⁻¹ • mz` are the images of the two unit measures, and
   `HarrisClozel.isCompatible_smul_subgroup` rescales the compatible triples. Both orbital
   integrals scale by `l` under `n ↦ l • n`, and cancelling `l` gives the identity.

**`upperFactorSingularIdentity`.** The spherical Haar measure `sphericalHaar (splitPlaceField w) r`
is inversion invariant (`Langlands.Unramified.sphericalHaar_isInvInvariant`), right invariant (it
is `generalLinearHaar`) and regular (`normalizedCompactOpenHaar_regular`); `upperFactorHaar` is
regular as a locally finite measure on a σ-compact metrizable group. The function
`upperFactorFunction` is locally constant, as a finite product of locally constant functions of
the cyclic coordinates, and has compact support (`hasCompactSupport_upperFactorFunction`), so it
is a Schwartz–Bruhat function. The factor data give the concordance of
`(upperFactorFunction, b(Π factorTestFunction))` (`SplitFactorData.concord`), and
`singularIdentity_of_selfDual` for `splitChartCyclicFactor D w (placeLabelAlgHom ...)` is the
claim.

## Origin

The identity is the singular case of the comparison of orbital integrals in unramified base
change for `GL_{r+1}` (J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula*, Annals of Math. Studies 120 (1989), Chapter 1, §3, Lemmas 3.4–3.7).
The sign is the Kottwitz sign of the inner form, `(-1)` to the difference of the lengths of the
two semisimple algebras. The Lean proof is the route described above: descent of both orbital
integrals to the commutants near the identity, matching of the descended orbital integrals at
regular slice points, and the elliptic germ identity on products of inner forms after a power
shift.
