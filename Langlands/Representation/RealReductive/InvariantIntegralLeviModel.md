# Local models of the invariant integral from the Levi reduction

Module `Langlands.Representation.RealReductive.InvariantIntegralLeviModel`.

Let `R` have connected real points, `𝔥` a θ-stable Cartan subalgebra with Cartan subgroup `H`,
`P = MAN` a parabolic pair whose split component is `𝔞 = 𝔥 ∩ 𝔭` (hypothesis `hSplit`), `Φ` a
positive system of the roots of `𝔥`, and `L = P.leviGroup` with compact Cartan subalgebra
`P.leviCartan 𝔥`, Cartan subgroup `T` and positive system `S = P.fullLeviPositiveSystem Φ`.
Write `h = t · exp Y` with `t ∈ T`, `Y ∈ 𝔞 ∩ ⁰𝔤` (`exists_leviZeroToSlice_mul_splitZeroExp`).

## Main results

- `ParabolicPair.exists_localModel_of_levi`: let `F` be a function on the ρ-cover `H̃` given at
  the regular points by the formula of the Levi reduction (Wallach 1988, 7.4.10, printed
  pp. 249–250),

  `F(h, z) = c · (z e^{−ρ_P(Y)} / w) · E((t, w), Y)`

  for every decomposition `h = t · exp Y` and every `(t, w)` in the ρ-cover `T̃`, where `E` is a
  family of functions on `T̃` parametrized by `Y ∈ 𝔞 ∩ ⁰𝔤` and jointly smooth (in the exponential
  chart and the parameter) at the points of `T̃` where no noncompact imaginary root character of
  `L` is `1`. Then at every point `x₀` of `H̃` where no noncompact imaginary root character of
  `G` is `1` (`rhoCoverNoncompactRegularSet`) there are an open neighbourhood `Ω` of `0` in the
  exponential chart and a function smooth on `Ω` agreeing with `Y ↦ F(x₀ · exp~ Y)` at the `Y`
  for which `x₀ · exp~ Y` is regular.
- `ParabolicPair.exists_noncompactRegular_smooth_of_levi`: let `Φ` be adapted to `P`. Given
  integrability of the regular orbital weight (`RegularOrbitalWeightIntegrableStatement R`), the
  parametric regularity theorem on compact Cartan subgroups
  (`ParametricCompactCartanInvariantIntegralStatement`), the continuity of the constant term
  (`ConstantTermContinuityStatement`) and the Levi reduction
  (`InvariantIntegralLeviReductionStatement`), the invariant integral `F_f` of a Schwartz
  function `f` agrees on the regular set with a function smooth on
  `rhoCoverNoncompactRegularSet`.
- `RealReductiveGroup.exists_noncompactRegular_smooth_invariantIntegral`: the same for every
  θ-stable Cartan subalgebra `𝔥` and every positive system `P` of its roots, under the same four
  inputs. This is the smoothness across the walls of the compact imaginary roots in clause (c)
  of `InvariantIntegralRegularityStatement` (Wallach 1988, 7.4.10; Bouaziz 1994, 3.3.1).
- `RealReductiveGroup.rhoCoverImaginaryRegularSet_subset_noncompactRegularSet`: the set where
  no imaginary root character is `1` lies in the set where no noncompact imaginary root
  character is `1`.

## Proof

**Local model.** Fix `x₀ = (t₀ exp Y₀, z₀)` and `w₀` with `(t₀, w₀) ∈ T̃` (a square root of
`ξ_{2ρ_S}(t₀)`). For `Y'` in `𝔥 ∩ ⁰𝔤` write `Y'_𝔨`, `Y'_𝔭` for its components in the Lie algebra
of `T` and in `𝔞 ∩ ⁰𝔤` (`cartanCompactProj`, `cartanSplitProj`). The chart identity
`(t₀ exp Y₀) exp Y' = (t₀ exp Y'_𝔨) exp (Y₀ + Y'_𝔭)` (`leviChart_mul_cartanZeroExp`) and the
multiplicativity of the covers turn the formula for `F` into

`F(x₀ exp~ Y') = c · (z₀ e^{ρ_Φ(Y')} e^{−ρ_P(Y₀ + Y'_𝔭)} / (w₀ e^{ρ_S(Y'_𝔨)})) ·
  E((t₀, w₀) exp~ Y'_𝔨, Y₀ + Y'_𝔭)`

at the regular points of the chart. Take `Ω` to be the open set of the chart where no
noncompact imaginary root character of `G` is `1`. On `Ω` the point `(t₀, w₀) exp~ Y'_𝔨` lies in
the set where no noncompact imaginary root character of `L` is `1`
(`mem_leviRhoCoverNoncompactRegularSet`), so the last factor is smooth in `Y'` by the joint
smoothness of `E` (`contDiffAt_mul_rhoCoverExp_prod`) composed with the linear map
`Y' ↦ (Y'_𝔨, Y₀ + Y'_𝔭)`; the prefactor is a product of exponentials of linear functions and of
the inverse of a nowhere vanishing smooth function.

**Smoothness.** Choose a Haar measure on `⁰L`, compatible measures on its compact Cartan
subgroup (`exists_isCompatible_cartanSubgroup`) and a Haar measure on `N`. Smoothness of `f` implies continuity
by `continuous_of_isSmoothOnZeroGroup`. At a regular point the orbital weight hypothesis
gives absolute convergence by `integrable_centralizingOrbitFunction_of_mem_rhoCoverRegularSet`.
The Levi reduction
gives the constant `c` and the formula for `F_f` with `E = E^L`, the smooth family of the
parametric theorem applied to `L` and to the family `Y ↦ (m ↦ f^{(P)}(m · exp Y))` of constant
terms of the `K`-conjugation average of `f`; that family satisfies the hypotheses of the
parametric theorem by the continuity of the constant term
(`ParabolicPair.constantTerm_family_hypotheses`). The local models above then give a smooth
extension through `regularExtension_of_localModel`. For a general positive system `P`, a
split-regular element of `𝔥 ∩ 𝔭` (`exists_cartan_splitRegular`) gives a cuspidal parabolic pair
with split component `𝔥 ∩ 𝔭` (`exists_cuspidalParabolic_of_cartan_splitRegular`) and a positive
system adapted to it (`exists_adapted_cartanPositiveSystem`); the result for that positive
system is transferred to `P` (`exists_isRhoCoverSmoothOn_transfer`).
