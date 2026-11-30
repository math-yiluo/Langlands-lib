# Convergence of intertwining integrals on the inverted-root tube

Module `Langlands.Global.AdelicIntertwiningInvertedRootIntegrabilityProof`.

`Langlands.Global.intertwiningInvertedRootIntegrability` proves
`Langlands.Global.IntertwiningInvertedRootIntegrabilityStatement.{u}`. In that setting there is
a bound `R` such that the intertwining integrand `v ↦ φ'_μ(n⁻¹ v g)` is integrable on
`(U_J(F) ∩ n U_{I'}(𝔸) n⁻¹) \ U_J(𝔸)` for every `g ∈ G(𝔸)` and every parameter `μ` of `P_{I'}`
that is `R`-regular for the roots inverted by `n` (`StandardParabolicFamily.IsInvertedRootRegular`).

## Proof

The integrand at `μ` is dominated by a constant multiple of the integrand at one fixed parameter
`ν₀`, at which the integral converges by the reflected-region theorem.

1. *A reference parameter.* Take `K_P = K` for every standard parabolic
   (`StandardParabolicFamily.isIwasawaCompact_of_minimal`) and the Levi retraction `π'` of `P_J`
   (`leviRetraction`). `intertwiningReflectedRegionIntegrability` applied to `P_{I'}`, `P_J` and
   `(n, c)` gives `R_refl` such that the integrand at `λ` is integrable for every `g` whenever
   `-wλ` is `R_refl`-regular for `P_J`, where `wλ = weylParameter (l_{I'}) c π' λ`. Choose an
   `R_refl`-regular parameter `τ` of `P_J` (`ParabolicRootPresentation.exists_regularParameter`).
   Since `c` is an isomorphism, `λ ↦ wλ` is a linear equivalence
   (`exists_weylParameter_linearEquiv`). Let `ν₀` be the parameter with `wν₀ = -τ`. The
   integrand at `ν₀` is then integrable for every `g`.

2. *The threshold.* `StandardParabolicFamily.exists_norm_heightPower_inv_eq_exp_sum` gives roots
   `β s` inverted by `n` and bounds `C s`. For every `v ∈ U_J(𝔸)` it gives coefficients
   `κ s ≤ C s` with `‖m_{P_{I'}}(n⁻¹ v)^λ‖ = exp (∑ s, κ s · L_s(λ))` for every `λ`, where
   `L_s(λ) = B(Re λ|_{A_{I'}}, β s)`. Put `R = ∑ s, |L_s(ν₀)|`. If `μ` is `R`-regular for the
   inverted roots, then `L_s(ν₀) ≤ R < L_s(μ)`, so `d_s = L_s(μ) - L_s(ν₀) ≥ 0` for every `s`.

3. *Pointwise domination.* Fix such `μ` and `g`. Represent a point of the quotient by
   `v ∈ U_J(𝔸)` and put `y = n⁻¹ v`. Since `κ s · d_s ≤ C s · d_s`, the formula of step 2 gives
   `‖m(y)^μ‖ ≤ D · ‖m(y)^{ν₀}‖` with `D = exp (∑ s, C s · d_s)`. The compact right-translation
   bound `IsIwasawaCompact.exists_norm_heightPower_mul_le` (for `{g}` at `μ`, and for `{g⁻¹}`
   at `ν₀`) gives constants `E₁`, `E₂` with `‖m(y g)^μ‖ ≤ E₁ ‖m(y)^μ‖` and
   `‖m(y)^{ν₀}‖ ≤ E₂ ‖m(y g)^{ν₀}‖`. Hence

   `‖φ'(y g) m(y g)^μ‖ ≤ E₁ D E₂ · ‖φ'(y g) m(y g)^{ν₀}‖`,

   that is, the integrand at `μ` is bounded by `E₁ D E₂` times the absolute value of the
   integrand at `ν₀`. The integrand at `μ` is continuous on the quotient
   (`IsIwasawaCompact.continuous_intertwiningIntegrand`, using the left `U_{I'}(𝔸)`-invariance of
   `φ'`), hence measurable. `MeasureTheory.Integrable.mono'` concludes.

The proof uses the exact height formula and no Fubini decomposition of the integral.

## Sources

The statement is Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series* (2024),
§2.2, p. 191 (`bernstein-lapid-2024-meromorphic-continuation-eisenstein`, journal PDF SHA-256
`6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`), after Mœglin–Waldspurger,
*Spectral decomposition and Eisenstein series* (1995), II.1.6 (iv), pp. 88–90
(`moeglin-waldspurger-1995-spectral-decomposition`, chapter file
`06.1_pp_78_100_Definitions.pdf`, SHA-256
`948dbfd356c2f068c1dc793a52e4c700334eb5236b740f1c775da535b747111c`). Mœglin–Waldspurger prove
(iv) by writing the operator as a product of rank-one operators along a reduced decomposition of
`w` and applying Fubini's theorem. The Lean proof follows the same reduced decomposition only
through the height formula of `Langlands.Global.AdelicIntertwiningInvertedRootHeight`, and
compares with a single parameter of the reflected regular region
(`Langlands.Global.AdelicIntertwiningReflectedRegionProof`) instead.
